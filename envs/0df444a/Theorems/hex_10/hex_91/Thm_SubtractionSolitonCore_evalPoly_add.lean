-- Prove2me | Theorems.hex_10.hex_91.Thm_SubtractionSolitonCore_evalPoly_add
-- name    : SubtractionSolitonCore.evalPoly_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:50.790032+00:00
-- url     : https://prove2.me/theorems/109128ce-08ad-5bd1-9602-1f229d37bc3a
-- title:
--   Eval Poly add (ARR-2026-3BW0CKW16W9KNB78)
-- statement:
--   Formalized theorem `SubtractionSolitonCore.evalPoly_add` from **Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games** (`ARR-2026-3BW0CKW16W9KNB78`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L397-L406

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.evalPoly_add (as bs : List Int) (t : Int) :
    evalPoly (polyAdd as bs) t = evalPoly as t + evalPoly bs t := by sorry
