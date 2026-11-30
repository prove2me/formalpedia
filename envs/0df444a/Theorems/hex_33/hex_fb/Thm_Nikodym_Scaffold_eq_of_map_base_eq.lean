-- Prove2me | Theorems.hex_33.hex_fb.Thm_Nikodym_Scaffold_eq_of_map_base_eq
-- name    : Nikodym.Scaffold.eq_of_map_base_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:05:26.212233+00:00
-- url     : https://prove2.me/theorems/33fb7d7d-f5cb-5573-a274-11c546d768f4
-- title:
--   Scaffold: eq of map base eq
-- statement:
--   Blueprint T01a: `φ` is injective on the base points `b(w)`, `w ∈ B ⊆ digitSpace`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L271-L282
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L271-L282

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.eq_of_map_base_eq (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    {w w' : Fin k → R} (hw : w ∈ digitSpace S n q k ρ) (hw' : w' ∈ digitSpace S n q k ρ)
    (h : φ (base n q k w) = φ (base n q k w')) : w = w' := by sorry
