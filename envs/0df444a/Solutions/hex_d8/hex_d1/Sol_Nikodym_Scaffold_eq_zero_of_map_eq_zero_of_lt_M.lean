-- Prove2me | solution 1 for Nikodym.Scaffold.eq_zero_of_map_eq_zero_of_lt_M
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:59:59.010163+00:00
-- url     : https://prove2.me/submissions/e1aec443-9b1e-4146-be65-fe3baddf3fc8

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_0c.hex_0c.Thm_Nikodym_Params_M_pow_le


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n)
    (hn1 : 1 ≤ n) (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) {T : ℝ} (hT : T < Params.M n q)
    {x : R} (hx : ∀ i, |σ i x| ≤ T) (h0 : φ x = 0) : x = 0 := by
  refine S.small_ker x h0 ?_
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hx (Classical.arbitrary ι))
  have hMq : ((Params.M n q : ℝ)) ^ n ≤ (q : ℝ) := by
    exact_mod_cast Params.M_pow_le hn1 hq1
  calc ∏ i, |σ i x| ≤ ∏ _i : ι, T := Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hx i
    _ = T ^ n := by rw [Finset.prod_const, Finset.card_univ, hn]
    _ < (Params.M n q : ℝ) ^ n := pow_lt_pow_left₀ hT hT0 (by omega)
    _ ≤ q := hMq
    _ = Fintype.card F := by rw [hqF]
end Nikodym.Scaffold
