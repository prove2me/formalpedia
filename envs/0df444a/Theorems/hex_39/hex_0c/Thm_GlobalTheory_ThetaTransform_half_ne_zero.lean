-- Prove2me | Theorems.hex_39.hex_0c.Thm_GlobalTheory_ThetaTransform_half_ne_zero
-- name    : GlobalTheory.ThetaTransform.half_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:37.309553+00:00
-- url     : https://prove2.me/theorems/390c4f3f-aa43-5ff2-8617-74bb739e54f8
-- title:
--   Theta Transform: half ne zero
-- statement:
--   The Theta Transform construction uses the half ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulInvOf.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoMulInvOf.lean#L53-L54

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaTransform
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
variable [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ)
omit [NumberField F] [Invertible (2 : AF F)]

theorem GlobalTheory.ThetaTransform.half_ne_zero [CharZero F] (l : Fin N) : half F N l ≠ 0 := by sorry
