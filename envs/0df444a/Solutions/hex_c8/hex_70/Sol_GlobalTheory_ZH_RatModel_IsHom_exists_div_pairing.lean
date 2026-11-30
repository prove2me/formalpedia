-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.exists_div_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:54:55.475241+00:00
-- url     : https://prove2.me/submissions/b2115265-888b-4e92-8b73-7147de346699

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_90.hex_31.Thm_GlobalTheory_ZH_RatModel_exists_pairing_eq
import Theorems.hex_58.hex_d8.Thm_GlobalTheory_ZH_RatModel_IsHom_map_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
variable {J : Type} [Fintype J]
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution {f : M'.Z ⟶ M.Z} (hf : M.IsHom M' φ f) (s : J → Ω') {I K : Type} [Fintype I]
    [Fintype K] {a : I → J → Ω} {b : K → J → Ω} {z : M'.Z}
    (h : Submodule.span (M.O (f z)) (Set.range a) = Submodule.span (M.O (f z)) (Set.range b)) {i : I}
    (hi : M'.Div (fun i => pairing φ s (a i)) i z) : ∃ k, M'.Div (fun k => pairing φ s (b k)) k z := by
  have h0 : pairing φ s (a i) ≠ 0 := hi.1
  have h1 : ∀ k, pairing φ s (b k) / pairing φ s (a i) ∈ M'.O z := fun k => by
    obtain ⟨c, hc, e⟩ := exists_pairing_eq (φ := φ) s (h ▸ Submodule.subset_span ⟨k, rfl⟩ :
      b k ∈ Submodule.span (M.O (f z)) (Set.range a))
    rw [e, Finset.sum_div]
    exact sum_mem fun i' _ => by
      rw [mul_div_assoc]
      exact mul_mem (hf.map_mem_O (hc i')) (hi.2 i')
  obtain ⟨d, hd, e⟩ := exists_pairing_eq (φ := φ) s (h ▸ Submodule.subset_span ⟨i, rfl⟩ :
      a i ∈ Submodule.span (M.O (f z)) (Set.range b))
  have e1 : ∑ k, (⟨φ (d k), hf.map_mem_O (hd k)⟩ * ⟨_, h1 k⟩ : M'.O z) = 1 := by
    refine Subtype.ext ?_
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, OneMemClass.coe_one, ← mul_div_assoc,
      ← Finset.sum_div, ← e, div_self h0]
  obtain ⟨k, -, hk⟩ := IsLocalRing.exists_of_isUnit_sum (e1 ▸ isUnit_one)
  obtain ⟨hk0, hk1⟩ := (isUnit_O_iff _).1 (isUnit_of_mul_isUnit_right hk)
  have hk2 : pairing φ s (b k) ≠ 0 := fun h => hk0 (by simp [h])
  refine ⟨k, hk2, fun k' => ?_⟩
  have := mul_mem (h1 k') hk1
  convert this using 1
  field_simp
end IsHom
end GlobalTheory.ZH.RatModel
