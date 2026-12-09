-- Prove2me | Theorems.hex_34.hex_99.Thm_SignlessIncidenceSNFCore_uniform_flower_dim
-- name    : SignlessIncidenceSNFCore.uniform_flower_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:03:24.742657+00:00
-- url     : https://prove2.me/theorems/3499960f-780b-5557-9a1a-07a7ee984b45
-- title:
--   Uniform flower dim: 12. Uniform odd-cycle flower dimension partition (b >= 2, S >= 2*b):
-- statement:
--   12. Uniform odd-cycle flower dimension partition (b >= 2, S >= 2*b):
--           (n - b - 1) + 2 + (b - 2) + 1 = n when b + 1 <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignlessIncidenceSNFCore.uniform_flower_dim` from `src/lean/SignlessIncidenceSNFCore.lean` (`ARR-2026-1YRQESPQRT8YWSG9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Unoriented Incidence Matrices and Signless Laplacians: Turan False-Twin Collapses, Pendant Invariance, and Odd-Cycle Cactus Flowe", AIRR.SCIENCE record ARR-2026-1YRQESPQRT8YWSG9, https://airr.science/papers/ARR-2026-1YRQESPQRT8YWSG9/ â€” src/lean/SignlessIncidenceSNFCore.lean#L70-L73

theorem SignlessIncidenceSNFCore.uniform_flower_dim (n b : Nat) (hb : 2 ≤ b) (hn : b + 1 ≤ n) :
    (n - b - 1) + 2 + (b - 2) + 1 = n := by sorry
