-- Prove2me | Theorems.hex_2a.hex_4f.Thm_GlobalTheory_T_stepCharacterLaws_normOneIdeles_of_kernelChain
-- name    : GlobalTheory.T.stepCharacterLaws_normOneIdeles_of_kernelChain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:39:35.545653+00:00
-- url     : https://prove2.me/theorems/2a4fc1b6-dcce-51c1-b5c8-4323ef951784
-- title:
--   T: step Character Laws norm One Ideles of kernel Chain
-- statement:
--   The T construction uses the step Character Laws norm One Ideles of kernel Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepCharacterLawsNormOneIdelesOfKernelChainStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepCharacterLawsNormOneIdelesOfKernelChainStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChain
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_67.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stepCharacterLaws_normOneIdeles_of_kernelChain : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => MuLaw t u μ dtU) := by sorry
