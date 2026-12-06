-- Prove2me | solution 1 for GlobalTheory.VB.IsTorsionFree.isTorsionFree_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:46:37.387623+00:00
-- url     : https://prove2.me/submissions/5bf91195-942c-4ee5-bff4-d0434cf507a8

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalksStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_81.hex_a2.Thm_GlobalTheory_VB_IsTorsionFree_eq_zero_of_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F : X.Modules}
namespace GlobalTheory.VB
namespace IsTorsionFree
theorem _root_.solution (h : IsTorsionFree F) (x : X) :
    Module.IsTorsionFree (X.presheaf.stalk x) (F.presheaf.stalk x :) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun a t hat => ?_
  obtain ⟨V, hV, a, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨T, hT, hxT, t, rfl⟩ := Twist.exists_germ_eq_of_mem hV t
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hT) x hxT a] at hat ⊢
  generalize X.presheaf.map (homOfLE hT).op a = b at hat ⊢
  by_cases hb : b = 0
  · exact Or.inl (by rw [hb, map_zero])
  · right
    rw [← QCoh.germ_smul, ← map_zero (ConcreteCategory.hom (F.presheaf.germ T x hxT))] at hat
    obtain ⟨W, hxW, i₁, i₂, e⟩ := F.presheaf.germ_eq x hxT hxT _ _ hat
    rw [map_zero, Scheme.Modules.map_smul] at e
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    have hb' : X.presheaf.map i₁.op b ≠ 0 := fun h0 =>
      hb (map_injective_of_isIntegral X i₁ (h0.trans (map_zero _).symm))
    have := h.eq_zero_of_smul hb' e
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf i₁ x hxW t, this, map_zero]
end IsTorsionFree
end GlobalTheory.VB
