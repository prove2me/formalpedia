-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_BlowUpLemma_hyp_12605ab57471
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:18.221902+00:00
-- url     : https://prove2.me/submissions/2899fa8b-1236-4e5c-8521-2c711e6a9810

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Theorems.hex_48.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_frobSq_isFrobPres_2ed3b7512902
import Theorems.hex_7f.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_gG_sq_071b42a7ab7e
import Theorems.hex_1c.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_pt_ne_558f17d2192d
import Theorems.hex_fc.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_pt_sub_621877caaca7
import Theorems.hex_ab.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_sameGeneric_scaledRankOne_84f9d2a4cf43
import Theorems.hex_c8.hex_34.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_scaledRankOne_le_standardRankOne_e42d058861f0
import Theorems.hex_0f.hex_31.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_smul_mem_scaledRankOne_29c5f3adfb59
import Theorems.hex_71.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_uG_isUnit_ea22499839b0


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace BlowUpLemma
theorem _root_.solution :
    Nat.Prime 2 ∧ IsUnit uG ∧ gG ^ 2 = uG * ((2 : ℕ) : GO) ∧
      IsModelOver GO (mcIdeal GO (ptCoord (Ω := FractionRing GaussianInt))) 0 ∧
      SameGeneric GO (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) ∧
      LatLE GO (ptCoord (Ω := FractionRing GaussianInt)) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) ∧
      (∀ s, mseg (ptCoord (Ω := FractionRing GaussianInt)) s ≠ 0 → ∀ v ∈ (std1 GO (ptCoord (Ω := FractionRing GaussianInt))).lat s,
        algebraMap GO (FractionRing GaussianInt) gG • v ∈
          (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)).lat s) ∧
      SameGeneric GO (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) ∧
      LatLE GO (ptCoord (Ω := FractionRing GaussianInt)) (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt))) ∧
      IsFrobPres GO 2 (ptCoord (Ω := FractionRing GaussianInt)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt)))
        (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) gG (GO_frac_ne gG gG_ne_zero)) (std1 GO (ptCoord (Ω := FractionRing GaussianInt)))
        (sc1 GO (ptCoord (Ω := FractionRing GaussianInt)) 2 (GO_frac_ne 2 two_ne_zero)) frobSq := by
  refine ⟨Nat.prime_two, uG_isUnit, gG_sq, ?_, sameGeneric_scaledRankOne GO (ptCoord (Ω := FractionRing GaussianInt)) gG gG_ne_zero _,
    scaledRankOne_le_standardRankOne GO (ptCoord (Ω := FractionRing GaussianInt)) gG _, fun s _ v hv => smul_mem_scaledRankOne GO (ptCoord (Ω := FractionRing GaussianInt)) gG _ s v hv,
    sameGeneric_scaledRankOne GO (ptCoord (Ω := FractionRing GaussianInt)) 2 two_ne_zero _, scaledRankOne_le_standardRankOne GO (ptCoord (Ω := FractionRing GaussianInt)) 2 _, frobSq_isFrobPres⟩
  rw [mcIdeal_of_one (IsFractionRing.injective GO (FractionRing GaussianInt)) pt_sub ptCoord_eq]
  exact isModelOver_bot GO pt_ne 0 (by rw [card_sigma_of_point pt_sub pt_ne]; simp)
end BlowUpLemma
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
