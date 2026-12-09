-- Prove2me | Theorems.hex_0b.hex_46.Thm_SignlessIncidenceSNFCore_turan_q_dim_sum
-- name    : SignlessIncidenceSNFCore.turan_q_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:02:31.406437+00:00
-- url     : https://prove2.me/theorems/0b463570-593c-55e2-a27e-decf852538c0
-- title:
--   Turan q dim sum: 4. Balanced Turan Signless Laplacian (a >= 3, m >= 2) dimension sum:
-- statement:
--   4. Balanced Turan Signless Laplacian (a >= 3, m >= 2) dimension sum:
--          (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.turan_q_dim_sum` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L24-L34

theorem SignlessIncidenceSNFCore.turan_q_dim_sum (a m : Nat) (ha : 3 ≤ a) (hm : 2 ≤ m) :
    (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m := by sorry
