-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp___9d952477e3e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:15.497842+00:00
-- url     : https://prove2.me/submissions/c2ac8ccc-845a-4c16-8aad-489359a60f8a

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Theorems.hex_47.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_cE_le_cE_d93c9f38064b
import Theorems.hex_3c.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_cE_le_stdE_4add1758e388
import Theorems.hex_04.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_pt_model_b42d523b4374
import Theorems.hex_13.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_quotIso_c_2c1f16a9e819
import Theorems.hex_c8.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_sameGeneric_cE_9dd083364206
import Theorems.hex_ab.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_sameGeneric_scaledRankOne_84f9d2a4cf43
import Theorems.hex_c8.hex_34.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_scaledRankOne_le_standardRankOne_e42d058861f0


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
namespace Bc
theorem _root_.solution :
    (IsModelOver O (mcIdeal O (ptCoord (Ω := FractionRing O))) 0 ∧
      SameGeneric O (ptCoord (Ω := FractionRing O)) (std1 O (ptCoord (Ω := FractionRing O))) (sc1 O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) ∧
      LatLE O (ptCoord (Ω := FractionRing O)) (sc1 O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) (std1 O (ptCoord (Ω := FractionRing O))) ∧
      QuotIso O (ptCoord (Ω := FractionRing O)) (std1 O (ptCoord (Ω := FractionRing O))) (sc1 O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) (std1 O (ptCoord (Ω := FractionRing O)))
        (sc1 O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O))) ∧
    (SameGeneric O (ptCoord (Ω := FractionRing O)) (stdE O (ptCoord (Ω := FractionRing O))) (cE O (ptCoord (Ω := FractionRing O)) _ (unif_sq_frac_ne O)) ∧
      SameGeneric O (ptCoord (Ω := FractionRing O)) (stdE O (ptCoord (Ω := FractionRing O))) (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) ∧
      LatLE O (ptCoord (Ω := FractionRing O)) (cE O (ptCoord (Ω := FractionRing O)) _ (unif_sq_frac_ne O)) (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) ∧
      LatLE O (ptCoord (Ω := FractionRing O)) (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) (stdE O (ptCoord (Ω := FractionRing O)))) :=
  ⟨⟨pt_model O, sameGeneric_scaledRankOne O (ptCoord (Ω := FractionRing O)) (unif O) (unif_ne_zero O) (unif_frac_ne O),
      scaledRankOne_le_standardRankOne O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O), quotIso_c O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)⟩,
    ⟨sameGeneric_cE O (ptCoord (Ω := FractionRing O)) _ (mul_ne_zero (unif_ne_zero O) (unif_ne_zero O)) (unif_sq_frac_ne O),
      sameGeneric_cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_ne_zero O) (unif_frac_ne O),
      cE_le_cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif O) (unif_frac_ne O) (unif_sq_frac_ne O),
      cE_le_stdE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)⟩⟩
end Bc
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
