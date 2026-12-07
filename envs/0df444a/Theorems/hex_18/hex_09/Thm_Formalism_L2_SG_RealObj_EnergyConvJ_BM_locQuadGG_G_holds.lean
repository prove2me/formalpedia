-- Prove2me | Theorems.hex_18.hex_09.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_locQuadGG_G_holds
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuadGG_G_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:58.600524+00:00
-- url     : https://prove2.me/theorems/1809580a-c5e9-596b-839c-e01b488da551
-- title:
--   BM: loc Quad GG G holds
-- statement:
--   The BM construction uses the loc Quad GG G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EClose.lean#L17-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/EClose.lean#L17-L34

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_87.hex_4a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EFinal
import Definitions.hex_03.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyConvClose
import Definitions.hex_ef.hex_22.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_bb.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_locQuadGG_G_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.S.Pv.ConvG
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM
set_option maxHeartbeats 400000

theorem Formalism.L2.SG.RealObj.EnergyConvJ.BM.locQuadGG_G_holds (hI : CompanionTheory.Lime.BM.Inputs2) : LocQuadGG_G := by sorry
