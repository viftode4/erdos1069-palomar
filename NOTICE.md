# Notices

This repository is licensed under CC BY-NC 4.0 (see `LICENSE`). It contains the following material
from other sources.

* **facebookresearch/autoformbench (CC BY-NC 4.0).** The 24 fields of `structure GraphDrawing` in
  `MathlibExt/Geometry/SzemerediTrotter/Drawing.lean` are the fields of the drawing structure of the
  crossing-number challenge of that benchmark, for which the crossing lemma proof was first written.
  The rest of that file, and every other file of this repository, is new.
* **facebookresearch/atlas-lean (Apache License 2.0, Copyright (c) Meta Platforms, Inc. and
  affiliates).** The definitions `richLines` and `richLinesBound` and the statement of
  `richLinesBound_holds` in `MathlibExt/Geometry/RichLinesSzemerediTrotterErdosProblem1069.lean`
  come from `WantedExt/Geometry/RichLinesSzemerediTrotterErdosProblem1069Wanted.lean`. The proof
  of `richLinesBound_holds` is new. The same code, split into small modules, is proposed to
  atlas-lean as a contribution under that repository's licence.
* **google-deepmind/formal-conjectures (Apache License 2.0, Copyright 2026 The Formal Conjectures
  Authors).** The statement of `Erdos1069.erdos_1069` with the definitions `Erdos1069.richLines`
  and `EuclideanGeometry.IsLine` (`FormalConjectures/ErdosProblems/1069.lean` and
  `FormalConjecturesForMathlib/Geometry/2d.lean`), and the lemmas `isLine_pair` and `line_pair_eq`
  of `Erdos1069Solution.lean` (after `FormalConjectures/ErdosProblems/211.lean`). Apache License,
  Version 2.0: <https://www.apache.org/licenses/LICENSE-2.0>.
