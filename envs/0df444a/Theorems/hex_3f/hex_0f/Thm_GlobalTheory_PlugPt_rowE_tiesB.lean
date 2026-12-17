-- Prove2me | Theorems.hex_3f.hex_0f.Thm_GlobalTheory_PlugPt_rowE_tiesB
-- name    : GlobalTheory.PlugPt.rowE_tiesB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:03.099704+00:00
-- url     : https://prove2.me/theorems/3f0fd078-1c20-52c5-8560-f53bdeadf319
-- title:
--   Plug Pt: row E ties B
-- statement:
--   The Plug Pt construction uses the row E ties B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RowETiesB.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RowETiesB.lean#L13-L28

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_95.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RayClassFieldsInCoefficientFieldConstructedPointStatement
import Definitions.hex_6f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightRaysOfRayRecStatement
import Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SideWeightCompatibleRayFieldStatement
import Definitions.hex_f3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SeriesUpdatePreservesParametersFreeConditionsRayFielStatement
import Definitions.hex_33.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RowETiesB
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlugPt

theorem GlobalTheory.PlugPt.rowE_tiesB : GlobalTheory.NT.RayField → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (𝒮 : Slots) (ν : NRead hL 𝒮) (Q : V4.Slot),
    CoreSlot 𝒮 → RowE (sAnd Q RayPosition) (linkOf (pinPt ν)) fun _ => TiesB := by sorry
