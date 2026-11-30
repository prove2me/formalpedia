-- Prove2me | Theorems.hex_03.hex_4b.Thm_GlobalTheory_PDA_Model_isStd_unique
-- name    : GlobalTheory.PDA.Model.isStd_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:57:35.362364+00:00
-- url     : https://prove2.me/theorems/034b25cd-76dd-5d75-a943-87f0b5a96127
-- title:
--   Model: is Std unique
-- statement:
--   The Model construction uses the is Std unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L57-L66

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}

theorem GlobalTheory.PDA.Model.isStd_unique {Q : PDPoly B} {δ : DividedPowers J} {η η' : DividedPowers (Q.ext J)}
    (h : Q.IsStd δ η) (h' : Q.IsStd δ η') : η = η' := by sorry
