-- Prove2me | Theorems.hex_21.hex_4f.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_BM_stepConvG_holds
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:50.871035+00:00
-- url     : https://prove2.me/theorems/214f9ad4-b43f-5429-a3e6-fd3e2e9142a1
-- title:
--   BM: step Conv G holds
-- statement:
--   The BM construction uses the step Conv G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocQuad1GHolds.lean#L128-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/LocQuad1GHolds.lean#L128-L129

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_ef.hex_22.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_EClose
import Definitions.hex_b3.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocQuad1GHolds
import Definitions.hex_f6.hex_d0.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocQuad1GHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_15.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_stepConvG_holds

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
open scoped InnerProductSpace ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
open Formalism.L2.SG.RealObj.EnergyConvJ.BM
variable {D : D7}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.BM.stepConvG_holds (hI : CompanionTheory.Lime.BM.Inputs2) : StepConvG := by sorry
