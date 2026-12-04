-- Prove2me | Theorems.hex_03.hex_de.Thm_GlobalTheory_TwistRowType_redHom_apply
-- name    : GlobalTheory.TwistRowType.redHom_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:22:15.148088+00:00
-- url     : https://prove2.me/theorems/03de5437-1302-59ac-af0b-f5c0ae8d9b37
-- title:
--   Twist Row Type: red Hom apply
-- statement:
--   The Twist Row Type construction uses the red Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOne.lean#L29-L29

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TwistRowType
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TwistRowType.redHom_apply (P : HeightOneSpectrum (𝓞 E)) (a : intSub P) : redHom P a = redP P a.1 := by sorry
