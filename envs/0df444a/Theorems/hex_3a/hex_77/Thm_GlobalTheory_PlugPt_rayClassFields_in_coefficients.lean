-- Prove2me | Theorems.hex_3a.hex_77.Thm_GlobalTheory_PlugPt_rayClassFields_in_coefficients
-- name    : GlobalTheory.PlugPt.rayClassFields_in_coefficients
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:42:18.506636+00:00
-- url     : https://prove2.me/theorems/3a77d708-a4c3-5956-8478-78f2164ca0a9
-- title:
--   Plug Pt: ray Class Fields in coefficients
-- statement:
--   The Plug Pt construction uses the ray Class Fields in coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RayClassFieldsInCoefficientFieldConstructedPoint.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/RayClassFieldsInCoefficientFieldConstructedPoint.lean#L7-L12

import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RayClassFieldsInCoefficientFieldConstructedPoint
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

theorem GlobalTheory.PlugPt.rayClassFields_in_coefficients : ∀ (K : Ctx) (β : BPt K), β.Is RayPosition → RayRec β.D β.O.ex.nch := by sorry
