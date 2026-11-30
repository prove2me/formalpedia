-- Prove2me | solution 1 for Formalism.AtG.height_h0_bound_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:11:23.729897+00:00
-- url     : https://prove2.me/submissions/fd0855d1-d6c8-4e61-8001-2980b0312c19

import Definitions.hex_26.hex_d3.Def_Formalism_LocalToGlobal_ExponentGrids_ScaledCoordinatesValuationLemma
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_43.hex_ae.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_KappaNormalise
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_ce.hex_f3.Def_Formalism_PairingDivisors_PairingDivisorProofs_SumValuationNat
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
import Definitions.hex_59.hex_15.Def_Formalism_TowerValuationBounds_TowerValuationProofs_SumAdditiveCharacterEqZero
import Definitions.hex_7a.hex_4a.Def_Lemmata_PlaneOverMembership_PlOverOfMem
import Definitions.hex_d8.hex_f4.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_FrameHeightOfDualSlope
import Theorems.hex_44.hex_3a.Thm_Formalism_AtG_grid_function_bound
import Theorems.hex_d3.hex_dd.Thm_Formalism_AtG_grid_bound_cm
import Theorems.hex_3c.hex_89.Thm_Formalism_AtG_untwisted_grid_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw PlOver meanLog)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef muMinDef htMap dualLat dualFrame)
noncomputable section
open Formalism Formalism.AtG
namespace Formalism.AtG
theorem _root_.solution : PassageSizeHypothesisCM := by
  intro K W κ _ _ _ _ _ _ _ _ _ _ D hD XE kap b' X' hXE hkap hX' R M Ψ T a dF EM hInf BF p2 bb
    hR hM hM0 hΨ hincl hEM hh hBF Tw Sq m dl rr cf zA zA' yy S0 cc ee qq B Bδ Ex I _ al x u y
    ha hsub hun hne hyy hcc hsq hHt hδ hcm hEx hsize
  have hg := grid_bound_cm K Sq m dl rr cf zA zA' yy S0 cc ee qq B Bδ Ex Tw I al x u y
    hne hyy hcc hsq hHt hδ hcm hEx
  rw [← untwisted_grid_bound K T Tw (fun w => ∏ ij, rr w ij) hsub
    (fun w hw hn => Finset.prod_eq_one fun ij _ => hun w hw hn ij)] at hg
  have h := grid_function_bound K W κ D hD XE kap b' X' hXE hkap hX' R M Ψ T a (fun w => ∏ ij, rr w ij) dF EM hInf
    _ BF hR hM hM0 hΨ hincl ha hEM hh hg hBF
  linarith
end Formalism.AtG
