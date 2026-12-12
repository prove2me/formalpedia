-- Prove2me | Theorems.hex_08.hex_96.Thm_Immanant2QuotientRG_w4_mu22_and_mu4_all_s_positive
-- name    : Immanant2QuotientRG.w4_mu22_and_mu4_all_s_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:25.720757+00:00
-- url     : https://prove2.me/theorems/08969222-ef6c-5f10-ab71-a0485e8cc5bf
-- title:
--   W4 mu22 and mu4 all s positive: Theorem 22 (COMPLETE w=4, mu=(2,2) AND mu=(4,), BOTH PARITIES: I_4(s) > 0 FOR ALL s >= 3):
-- statement:
--   Theorem 22 (COMPLETE w=4, mu=(2,2) AND mu=(4,), BOTH PARITIES: I_4(s) > 0 FOR ALL s >= 3):
--       Certifies strict positivity of every factor of I_4(s) for both (2,2) and (4,) across s >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.w4_mu22_and_mu4_all_s_positive` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L431-L447

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w4_mu22_and_mu4_all_s_positive (t : Nat) :
    let s : Int := (t : Int) + 3
    0 < (2 * s + 1) * (2 * s + 1) ∧
    0 < 2 * s - 5 ∧
    0 < s + 1 ∧ 0 < s + 2 ∧ 0 < s + 3 ∧ 0 < s + 4 ∧
    0 < s * s + s + 2 ∧ 0 < s * s + s + 4 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 8 ∧
    0 < s * s + s + 10 ∧ 0 < s * s + s + 12 := by sorry
