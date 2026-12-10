-- Prove2me | Theorems.hex_2e.hex_64.Thm_GlobalTheory_T_unramified_class_of_cm_host
-- name    : GlobalTheory.T.unramified_class_of_cm_host
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:20:28.64253+00:00
-- url     : https://prove2.me/theorems/2e64b400-6ac0-5e98-b8f1-9b89927494d4
-- title:
--   T: unramified class of cm host
-- statement:
--   The T construction uses the unramified class of cm host property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedClassOfCmHostStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedClassOfCmHostStatement.lean#L8-L9

import Mathlib
import Definitions.hex_86.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedClassOfCmHost
import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_ce.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedClassOfCmHostStatement
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramified_class_of_cm_host : ∀ D : D7, letI : IsCMField D.host.E := D.host.isCMField_hostE; GlobalTheory.UCls.Unr D.host.E := by sorry
