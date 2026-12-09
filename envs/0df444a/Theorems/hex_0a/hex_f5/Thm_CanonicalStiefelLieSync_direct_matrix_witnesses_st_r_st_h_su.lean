-- Prove2me | Theorems.hex_0a.hex_f5.Thm_CanonicalStiefelLieSync_direct_matrix_witnesses_st_r_st_h_su
-- name    : CanonicalStiefelLieSync.direct_matrix_witnesses_st_r_st_h_su
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:26.80018+00:00
-- url     : https://prove2.me/theorems/0af5669f-6b0d-5aa4-9b86-30b22e899cce
-- title:
--   Direct matrix witnesses st r st h su (ARR-2026-6RV8JCRV0X9GNAQ9)
-- statement:
--   Formalized theorem `CanonicalStiefelLieSync.direct_matrix_witnesses_st_r_st_h_su` from **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L1035-L1045

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.direct_matrix_witnesses_st_r_st_h_su :
    stR24_direct_witness = (16000, 5000) ∧
    sp1_direct_witness = (36000, 7500) ∧
    -- Verify exact match with formulas:
    -- St_R(2,4): 16000 / 3125 = 128/25 = 2*(8/5)^2; 5000 / 625 = 8 = 2*(4+2-2)
    (16000 * 25 = 128 * 3125) ∧ (5000 = 8 * 625) ∧
    -- Sp(1): 36000 / 3125 = 288/25 = 8*(4/5) + 8*(4/5)^2; 7500 / 625 = 12 = 4*1*(1+1+1)
    (36000 * 25 = 288 * 3125) ∧ (7500 = 12 * 625) ∧
    -- SU(4) center i*I_4: C=0, S=4, Re tr(M^2)=-4 -> 16*T = 16*(16-16) + (0+0-8*(-4)-32) = 0
    (16 * (16 - 16) + (0 + 0 - 8 * (-4) - 32) = (0 : Int)) := by sorry
