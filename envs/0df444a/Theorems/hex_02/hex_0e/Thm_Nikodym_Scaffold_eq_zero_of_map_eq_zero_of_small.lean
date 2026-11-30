-- Prove2me | Theorems.hex_02.hex_0e.Thm_Nikodym_Scaffold_eq_zero_of_map_eq_zero_of_small
-- name    : Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:21.482686+00:00
-- url     : https://prove2.me/theorems/020ebd6a-f8b6-523c-aeba-81750137bdf4
-- title:
--   Scaffold: eq zero of map eq zero of small
-- statement:
--   Blueprint T01b: if `φ δ = 0` and `δ ∈ box (2 γ M + 2 ρ² (k + 1) M)` then `δ = 0`, because
--   `2 γ + 2 ρ² (k + 1) < 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L322-L334
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L322-L334

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_small (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q)
    (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n)) (hγ : γ = 1 / 10) {δ : R}
    (hδ : ∀ i, |σ i δ| ≤ 2 * γ * Params.M n q + 2 * ρ ^ 2 * (k + 1) * Params.M n q)
    (h0 : φ δ = 0) : δ = 0 := by sorry
