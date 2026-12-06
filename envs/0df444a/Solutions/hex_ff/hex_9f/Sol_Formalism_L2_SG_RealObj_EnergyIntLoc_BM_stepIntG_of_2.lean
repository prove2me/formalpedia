-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.EnergyIntLoc.BM.stepIntG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:13.805689+00:00
-- url     : https://prove2.me/submissions/a4d96b9f-332a-4aaf-bdb9-dadb002a7914

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_0f.hex_c4.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocDDQ
import Definitions.hex_39.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UMatInvMul
import Definitions.hex_a7.hex_85.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_StepIntGOf
import Theorems.hex_96.hex_98.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_BM_locOrbG_of
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3a.hex_07.Thm_Formalism_L2_SG_RealObj_EnergyIntLoc_locOrbG_of
import Theorems.hex_e7.hex_06.Thm_Formalism_L2_SG_RealObj_EnergyInt_stepIntG_of_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntLoc
open Formalism.L2.SG.RealObj.EnergyIntLoc.BM
variable {k r : ℕ}
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyIntLoc.BM
theorem _root_.solution (hI : CompanionTheory.Lime.BM.Inputs2) (hRT : ReproTr) (hL2 : L2RightTranslation) (hGp : GapOfHyp)
    (hLF : ∀ (D : D7), Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∀ (X : HidaSetting D) (θ : ℝ) (C : Choice X θ), LocFactor C) :
    Formalism.L2.SG.RealObj.EnergyInt.StepIntG :=
  Formalism.L2.SG.RealObj.EnergyInt.stepIntG_of_loc (Formalism.L2.SG.RealObj.EnergyIntLoc.BM.locOrbG_of hI hRT hL2 hGp hLF)
end Formalism.L2.SG.RealObj.EnergyIntLoc.BM
