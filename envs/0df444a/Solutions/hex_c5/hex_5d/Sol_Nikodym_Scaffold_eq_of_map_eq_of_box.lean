-- Prove2me | solution 1 for Nikodym.Scaffold.eq_of_map_eq_of_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:08:29.045222+00:00
-- url     : https://prove2.me/submissions/1b574f9d-3cc3-4ec5-9156-8b66f180ac0d

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_d8.hex_d1.Thm_Nikodym_Scaffold_eq_zero_of_map_eq_zero_of_lt_M
import Theorems.hex_93.hex_d9.Thm_Nikodym_Scaffold_box_sub


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : 2 * T < Params.M n q)
    {x y : R} (hx : ∀ i, |σ i x| ≤ T) (hy : ∀ i, |σ i y| ≤ T) (hxy : φ x = φ y) : x = y := by
  have hsub : ∀ i, |σ i (x - y)| ≤ T + T := box_sub hx hy
  have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have := S.eq_zero_of_map_eq_zero_of_lt_M hn hn1 hqF hq1 (by linarith : T + T < Params.M n q)
    hsub h0
  exact sub_eq_zero.mp this
end Nikodym.Scaffold
