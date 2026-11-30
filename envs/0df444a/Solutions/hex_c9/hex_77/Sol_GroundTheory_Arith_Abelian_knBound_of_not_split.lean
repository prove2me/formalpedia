-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_of_not_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:11:31.014309+00:00
-- url     : https://prove2.me/submissions/f2acda02-a0fc-4ec5-878b-e24769caa04b

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Theorems.hex_de.hex_1f.Thm_P2M_GroundTheory_Arith_Abelian_not_dvd___of_hasGoodReduction_e8aef2f05cbe
import Theorems.hex_7e.hex_05.Thm_P2M_GroundTheory_Arith_Abelian_dvd_c__of_hasAdditiveReduction_18c601677c12
import Theorems.hex_9e.hex_0e.Thm_GroundTheory_Arith_Abelian_notScalable_of_isMinimal
import Theorems.hex_cc.hex_69.Thm_P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
import Theorems.hex_bb.hex_71.Thm_GroundTheory_Arith_Abelian_knBound_good
import Theorems.hex_59.hex_5f.Thm_GroundTheory_Arith_Abelian_knBound_nonsplit
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_28.hex_e4.Thm_GroundTheory_Arith_Abelian_knBound_additive


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))]
    (hns : ¬(W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪) : KNBound K W 4 := by
  have hΔ := Δ_ne_zero_of_isElliptic K W
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := 𝒪) (W := W.map (algebraMap 𝒪 K)) with hg | hm | ha
  · exact (knBound_good K W hπ (not_dvd_Δ_of_hasGoodReduction K W hπ hg)).mono K (by norm_num)
  · exact (knBound_nonsplit K W hπ hm hns).mono K (by norm_num)
  · exact knBound_additive K W hπ hΔ (notScalable_of_isMinimal K W hπ hΔ)
      (dvd_c₄_of_hasAdditiveReduction K W hπ ha)
end GroundTheory.Arith.Abelian
