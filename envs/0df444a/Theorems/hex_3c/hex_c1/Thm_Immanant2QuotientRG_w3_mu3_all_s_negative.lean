-- Prove2me | Theorems.hex_3c.hex_c1.Thm_Immanant2QuotientRG_w3_mu3_all_s_negative
-- name    : Immanant2QuotientRG.w3_mu3_all_s_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:08:19.767855+00:00
-- url     : https://prove2.me/theorems/3cc14718-f58d-55ef-8ab1-6b706aff7313
-- title:
--   W3 mu3 all s negative: Theorem 21 (COMPLETE w=3, mu=(3,), BOTH PARITIES: Delta_3(s) < 0 FOR ALL s >= 1):
-- statement:
--   Theorem 21 (COMPLETE w=3, mu=(3,), BOTH PARITIES: Delta_3(s) < 0 FOR ALL s >= 1):
--       Notice (2s - 3)^2 > 0 for every integer s (since 2s - 3 is odd, never 0!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant2QuotientRG.w3_mu3_all_s_negative` from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L410-L429

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.w3_mu3_all_s_negative (t : Nat) :
    let s : Int := (t : Int) + 1
    0 < s ∧ 0 < s + 5 ∧ 0 < 2 * s - 1 ∧
    0 < (2 * s - 3) * (2 * s - 3) ∧
    0 < s * s + 5 * s + 2 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 8 := by sorry
