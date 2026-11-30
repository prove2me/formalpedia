-- Prove2me | Theorems.hex_1a.hex_c1.Thm_Nikodym_Scaffold_no_collision
-- name    : Nikodym.Scaffold.no_collision
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:43:15.743804+00:00
-- url     : https://prove2.me/theorems/1ac1a390-b0ca-558c-be4a-e635a89bca90
-- title:
--   Scaffold: no collision
-- statement:
--   Blueprint T01c (collision): if `p(a', w') = p(a, w) + μ v(w)` with `a, a' ∈ A ^ k` and
--   `w, w' ∈ B`, then `(a', w') = (a, w)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L484-L545
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean#L484-L545

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}

theorem Nikodym.Scaffold.no_collision (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    (hAs : ∀ a ∈ A, trace σ a = s) {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w')
    {a a' w w' : Fin k → R} (ha : a ∈ Fintype.piFinset fun _ ↦ A) (hw : w ∈ B)
    (ha' : a' ∈ Fintype.piFinset fun _ ↦ A) (hw' : w' ∈ B) (μ : F)
    (hcol : pt φ n q k a' w' = pt φ n q k a w + μ • dir φ w) : a' = a ∧ w' = w := by sorry
