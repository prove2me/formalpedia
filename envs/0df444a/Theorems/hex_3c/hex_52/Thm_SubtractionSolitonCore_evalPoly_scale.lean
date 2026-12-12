-- Prove2me | Theorems.hex_3c.hex_52.Thm_SubtractionSolitonCore_evalPoly_scale
-- name    : SubtractionSolitonCore.evalPoly_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:58.961857+00:00
-- url     : https://prove2.me/theorems/3c52bc94-7f2d-5eda-b6c2-2c9bcd186140
-- title:
--   Eval Poly scale (ARR-2026-3BW0CKW16W9KNB78)
-- statement:
--   Formalized theorem `SubtractionSolitonCore.evalPoly_scale` from **Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games** (`ARR-2026-3BW0CKW16W9KNB78`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L408-L414

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.evalPoly_scale (c : Int) (as : List Int) (t : Int) :
    evalPoly (polyScale c as) t = c * evalPoly as t := by sorry
