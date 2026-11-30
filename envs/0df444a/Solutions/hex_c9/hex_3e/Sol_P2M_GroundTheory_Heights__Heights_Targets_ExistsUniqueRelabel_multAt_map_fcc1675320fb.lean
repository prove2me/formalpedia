-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_multAt_map_fcc1675320fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:33:00.618299+00:00
-- url     : https://prove2.me/submissions/744426d5-d631-4946-829f-a8ef954ab697

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Theorems.hex_f5.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isPrime_map_4e84efccef29
import Theorems.hex_90.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_length_map_8e436c9e22c2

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
namespace GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
theorem _root_.solution (φ : MRingOver F ι ≃+* MRingOver F ι') (V W : Ideal (MRingOver F ι))
    [hW : W.IsPrime] (hVW : V ≤ W) (f : MRingOver F ι) :
    multAt (V.map (φ : MRingOver F ι →+* MRingOver F ι') ⊔ Ideal.span {φ f})
        (W.map (φ : MRingOver F ι →+* MRingOver F ι')) =
      multAt (V ⊔ Ideal.span {f}) W := by
  have hW' : (W.map (φ : MRingOver F ι →+* MRingOver F ι')).IsPrime := isPrime_map φ W
  rw [multAt, multAt, dif_pos hW, dif_pos hW']
  exact congrArg ENat.toNat (length_map φ V W hVW f)
end GroundTheory.Heights₂.Heights.Targets.ExistsUniqueRelabel
