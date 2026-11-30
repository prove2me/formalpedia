-- Prove2me | Theorems.hex_16.hex_a4.Thm_Formalism_MainNotions_J_log_rPr_le
-- name    : Formalism.MainNotions.J.log_rPr_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:09:22.474884+00:00
-- url     : https://prove2.me/theorems/16a42c8a-b702-5035-a415-7daf1c2fada1
-- title:
--   J: log r Pr le
-- statement:
--   The J construction uses the log r Pr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L64-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/FamilyAuxiliaryPrimeSize.lean#L64-L87

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.log_rPr_le : ∃ C : ℝ, 0 < C ∧ ∀ D : D7,
    Real.log (AbsolutelyIrreducibleSpan.rPr D : ℝ) ≤ C * Real.log (2 * (((zPr D).primeFactors.card : ℝ) + 3)) ^ 2 := by sorry
