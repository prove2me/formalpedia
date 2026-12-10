-- Prove2me | Theorems.hex_40.hex_a2.Thm_NonAbelianFourierCoxeterRicci_crystallographic_order5_and_double_cover
-- name    : NonAbelianFourierCoxeterRicci.crystallographic_order5_and_double_cover
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:50.16507+00:00
-- url     : https://prove2.me/theorems/40a2fa06-a529-5a67-ae9f-51a100bce460
-- title:
--   Crystallographic order5 and double cover: Theorem 18 (Crystallographic Order-5 Planar Bezout Obstruction & Double-Cover Order Doubling):
-- statement:
--   Theorem 18 (Crystallographic Order-5 Planar Bezout Obstruction & Double-Cover Order Doubling):
--       Every cyclic subgroup `C_m` (`m >= 5`) and binary dihedral group `2D_n` (`n >= 3`, containing `C_{2n}`)
--       strictly exceeds the 2D Bezout ceiling `2^2 = 4`; moreover, lifting order-3 and order-4 rotations
--       of `A_4, S_4 subset SO(3)` (`3, 4 <= 2^2`) to `2T, 2O subset SU(2)` doubles their orders to `6, 8 > 4`
--       while `|2T| = 24, |2O| = 48, |2I| = 120` also exceed the 4D Bezout cap `2^4 = 16`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.crystallographic_order5_and_double_cover` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L240-L249

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.crystallographic_order5_and_double_cover (m n : Nat) (hm : 5 ≤ m) (hn : 3 ≤ n) :
    (2 ^ 2 < m ∧ 2 ^ 2 < 2 * n) ∧
    (3 ≤ 2 ^ 2 ∧ 4 ≤ 2 ^ 2 ∧ 2 ^ 2 < 2 * 3 ∧ 2 ^ 2 < 2 * 4) ∧
    (8 ≤ 2 ^ 4 ∧ 2 ^ 4 < 24 ∧ 2 ^ 4 < 48 ∧ 2 ^ 4 < 120) := by sorry
