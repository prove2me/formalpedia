-- Prove2me | Theorems.hex_32.hex_e5.Thm_P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
-- name    : P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:44:39.433484+00:00
-- url     : https://prove2.me/theorems/32e5647f-7570-4b94-8b31-f76adafc85f9
-- title:
--   P2 M Upper Theory V Pa Lim  o0 surj 9374d09792d7: P2 M Upper Theory V Pa Lim  o0 surj 9374d09792d7
-- statement:
--   The P2 M Upper Theory V Pa Lim  o0 surj 9374d09792d7 construction uses the P2 M Upper Theory V Pa Lim  o0 surj 9374d09792d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/SecondSelmerSpanBoundAtAllLevels.lean#L142-L144

import Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchedSupportCompletions
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs
import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
variable {l : ℕ} [Fact l.Prime] {L : Loc}
open UpperTheory.V.Pa.Lim
variable {G0 : Glob l L} {T : TWGrp G0} (Λ : Lim T)

theorem P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7 : Function.Surjective Λ.πo0 := by sorry

alias «UpperTheory».«V».«Pa».«Lim».«πo0_surj» := P2M_UpperTheory_V_Pa_Lim__o0_surj_9374d09792d7
