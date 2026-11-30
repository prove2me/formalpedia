-- Prove2me | Theorems.hex_3d.hex_5f.Thm_HostParam_SlopeTestRemainingChoices_GaussRoot_eq_or_neg
-- name    : HostParam.SlopeTestRemainingChoices.GaussRoot.eq_or_neg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:56.585599+00:00
-- url     : https://prove2.me/theorems/3d5fe498-3af1-46c9-972c-ff608e3455c8
-- title:
--   Gauss Root: eq or neg
-- statement:
--   The Gauss Root construction uses the eq or neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L51-L52

import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicArithmetic_QuadraticCharacters_A0InfStabilizerTrivial
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open HostParam
open HostParam.SlopeTestRemainingChoices HostParam.SlopeTestRemainingChoices.GaussRoot

theorem HostParam.SlopeTestRemainingChoices.GaussRoot.eq_or_neg {K : Type} [Field K] {a b c : K} (ha : a ^ 2 = c) (hb : b ^ 2 = c) :
    a = b ∨ a = -b := by sorry
