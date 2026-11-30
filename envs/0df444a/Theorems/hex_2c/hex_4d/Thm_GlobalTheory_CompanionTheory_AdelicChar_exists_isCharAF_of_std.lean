-- Prove2me | Theorems.hex_2c.hex_4d.Thm_GlobalTheory_CompanionTheory_AdelicChar_exists_isCharAF_of_std
-- name    : GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF_of_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:40.818564+00:00
-- url     : https://prove2.me/theorems/2c4d8ad7-b747-5138-ba37-d6baae54f2be
-- title:
--   Adelic Char: exists is Char AF of std
-- statement:
--   The Adelic Char construction uses the exists is Char AF of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/HermitianForms/ExistsIsCharAFOfStd.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/HermitianForms/ExistsIsCharAFOfStd.lean#L10-L15

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_04.hex_78.Def_Formalism_UnipotentAdelicQuotients_StdAdditiveCharExists
import Definitions.hex_90.hex_ef.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_BridgeStdAddChar
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicChar

theorem GlobalTheory.CompanionTheory.AdelicChar.exists_isCharAF_of_std :
    HeckeCharacterZeroLocus.StdAdditiveCharExists → ∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyReal F →
      ∃ ψ, IsCharAF F ψ := by sorry
