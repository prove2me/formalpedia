-- Prove2me | Theorems.hex_39.hex_aa.Thm_GromovDistanceSNFCore_uniform_odd_cactus_mult_sum
-- name    : GromovDistanceSNFCore.uniform_odd_cactus_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:04:17.751532+00:00
-- url     : https://prove2.me/theorems/39aa23b2-818c-595b-9775-2e87036306dc
-- title:
--   Uniform odd cactus mult sum: 13. Uniform odd-cycle cactus C(C_{2k+1}^(b)) vertex-order multiplicity sum (k >= 1, b >= 2):
-- statement:
--   13. Uniform odd-cycle cactus C(C_{2k+1}^(b)) vertex-order multiplicity sum (k >= 1, b >= 2):
--       (b*(2k - 1) + 2) + (b - 2) + 1 = 1 + b*(2k).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.uniform_odd_cactus_mult_sum` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L102-L113

theorem GromovDistanceSNFCore.uniform_odd_cactus_mult_sum (k b : Nat) (hk : 1 <= k) (hb : 2 <= b) :
    (b * (2 * k - 1) + 2) + (b - 2) + 1 = 1 + b * (2 * k) := by sorry
