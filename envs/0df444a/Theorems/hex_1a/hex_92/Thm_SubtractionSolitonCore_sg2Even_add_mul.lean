-- Prove2me | Theorems.hex_1a.hex_92.Thm_SubtractionSolitonCore_sg2Even_add_mul
-- name    : SubtractionSolitonCore.sg2Even_add_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:50:09.866267+00:00
-- url     : https://prove2.me/theorems/1a92c062-e1d7-5ba1-85a8-2d8ad870e046
-- title:
--   Sg2 Even add mul: Auxiliary lemma: `sg2Even k` is invariant under arbitrary multiples of `2k + 1`
-- statement:
--   Auxiliary lemma: `sg2Even k` is invariant under arbitrary multiples of `2k + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.sg2Even_add_mul` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L92-L96

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.sg2Even_add_mul (k n q : Nat) :
    sg2Even k (n + q * (2 * k + 1)) = sg2Even k n := by sorry
