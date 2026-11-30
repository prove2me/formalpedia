-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.MC.theoremMXB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:08:48.383798+00:00
-- url     : https://prove2.me/submissions/24673580-0cd4-499f-a97d-b1a7878e1e83

import Definitions.hex_2b.hex_fc.Def_Formalism_PolynomialDimension_ChainOrderLetters
import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
import Definitions.hex_9c.hex_90.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_NatLogLeOfLe
import Definitions.hex_58.hex_17.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GammaZeroIntegral
import Definitions.hex_d5.hex_ee.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMXBOfPoint
import Definitions.hex_ab.hex_c4.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GramHypothesisOfLogBound
import Theorems.hex_32.hex_bf.Thm_Formalism_InvariantFactorPaths_MC_meanGamX
import Theorems.hex_13.hex_39.Thm_Formalism_CountingSumsFrames_monomial_count
import Theorems.hex_70.hex_45.Thm_Formalism_GM_DimensionMonotonicity_highest_weight_dim_monotone
import Theorems.hex_c3.hex_d2.Thm_Formalism_GM_TM_existsAdaptedBasis
import Theorems.hex_17.hex_d9.Thm_Formalism_GM_Top_badCrit
import Theorems.hex_3c.hex_fe.Thm_Formalism_GM_Top_smithZp
import Theorems.hex_e8.hex_42.Thm_Formalism_GM_adaptedBasis
import Theorems.hex_04.hex_8b.Thm_Formalism_GM_bad_criterion_holds
import Theorems.hex_d5.hex_70.Thm_Formalism_GM_smith_form_p_adic_integers
import Theorems.hex_21.hex_8a.Thm_Formalism_InvariantFactorPaths_MC_partnerMX_of_parts
import Theorems.hex_dc.hex_30.Thm_Formalism_InvariantFactorPaths_MC_partner_condition_holds
import Theorems.hex_d6.hex_a6.Thm_Formalism_InvariantFactorPaths_MC_pointMX_of_partner
import Theorems.hex_7d.hex_d3.Thm_Formalism_InvariantFactorPaths_MC_theoremMXB_of_point
import Theorems.hex_33.hex_b9.Thm_Formalism_InvariantFactorPaths_MC_tieOpsX_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.MC
theorem _root_.solution : TheoremMXB :=
  theoremMXB_of_point meanGamX
    (by first | exact DimensionMonotonicity.highest_weight_dim_monotone | exact Formalism.GM.DimensionMonotonicity.highest_weight_dim_monotone | exact Formalism.GM.M.DimensionMonotonicity.highest_weight_dim_monotone | exact Formalism.GM.TM.DimensionMonotonicity.highest_weight_dim_monotone)
    (by first | exact monomial_count | exact Formalism.GM.monomial_count | exact Formalism.GM.M.monomial_count | exact Formalism.GM.TM.monomial_count)
    (by first | exact Formalism.GM.Top.smithZp | exact Formalism.GM.smith_form_p_adic_integers | exact Formalism.GM.TM.smith_form_p_adic_integers | exact Formalism.GM.M.smith_form_p_adic_integers)
    (by first | exact Formalism.GM.TM.existsAdaptedBasis | exact Formalism.GM.existsAdaptedBasis | exact Formalism.GM.Top.adaptedBasis)
    (pointMX_of_partner
      (by first | exact bad_criterion_holds | exact Formalism.InvariantFactorPaths.MC.bad_criterion_holds | exact Formalism.GM.bad_criterion_holds | exact Formalism.InvariantFactorPaths.MC.Top.badCrit | exact Formalism.GM.Top.badCrit)
      (partnerMX_of_parts tieOpsX_main (by first | exact partner_condition_holds | exact Formalism.InvariantFactorPaths.MC.Top.yPartnerC | exact Formalism.InvariantFactorPaths.MC.Top.yPartner)))
end Formalism.InvariantFactorPaths.MC
