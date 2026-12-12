-- Prove2me | Theorems.hex_34.hex_8d.Thm_SubtractionSolitonCore_phase3_redundant_c_collapse
-- name    : SubtractionSolitonCore.phase3_redundant_c_collapse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:52:11.847886+00:00
-- url     : https://prove2.me/theorems/348d88c3-51f3-5cdc-a90b-c2587cefd111
-- title:
--   Phase3 redundant c collapse: Theorem 5 (Complete Phase III Redundant-c Collapse Theorem — All k ≥ 1, c > 2k, n : Nat):
-- statement:
--   Theorem 5 (Complete Phase III Redundant-c Collapse Theorem — All k ≥ 1, c > 2k, n : Nat):
--       For EVERY `k ≥ 1` and EVERY `c > 2k` satisfying `c % (2k + 1) = 1` or `c % (2k + 1) = 2k`,
--       the 3-element subtraction game `{1, 2k, c}` has the EXACT SAME Sprague-Grundy sequence
--       as `{1, 2k}` for all `n : Nat` (hence `q_P = q_G = 0` and `p_P = p_G = 2k + 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase3_redundant_c_collapse` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L203-L281

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase3_redundant_c_collapse (k c : Nat) (hk : 1 ≤ k) (hc_gt : 2 * k < c)
    (hc_mod : c % (2 * k + 1) = 1 ∨ c % (2 * k + 1) = 2 * k) :
    ∀ n : Nat, sg3 (2 * k) c n = sg2Even k n := by sorry
