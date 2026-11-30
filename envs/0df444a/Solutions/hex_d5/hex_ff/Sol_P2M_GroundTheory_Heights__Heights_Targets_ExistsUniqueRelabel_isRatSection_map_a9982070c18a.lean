-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRatSection_map_a9982070c18a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:51:46.331217+00:00
-- url     : https://prove2.me/submissions/92f1bba6-c645-40c0-a191-050854324f22

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Theorems.hex_44.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_mem_map_iff_702b680ecd84
import Theorems.hex_92.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isMultiHomog_ren_f61869dec676

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
  {K' : Type*} [Fintype K'] {ι' : K' → Type*} [∀ k, Fintype (ι' k)]
variable (e : K ≃ K') (σ : (Σ k, ι k) ≃ (Σ k', ι' k')) (hσ : ∀ p, (σ p).1 = e p.1)
include hσ
namespace GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
theorem _root_.solution {V : Ideal (MRingOver F ι)} {A : K → ℤ} {f g : MRingOver F ι}
    (h : IsRatSection V A f g) :
    IsRatSection (V.map (ren (F := F) σ : MRingOver F ι →+* MRingOver F ι')) (A ∘ e.symm) (ren σ f)
      (ren σ g) := by
  obtain ⟨α, β, hf, hg, hfV, hgV, hd⟩ := h
  refine ⟨α ∘ e.symm, β ∘ e.symm, isMultiHomog_ren e σ hσ hf, isMultiHomog_ren e σ hσ hg,
    fun h => hfV ((mem_map_iff _ _ _).1 h), fun h => hgV ((mem_map_iff _ _ _).1 h),
    fun k' => hd (e.symm k')⟩
end GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
