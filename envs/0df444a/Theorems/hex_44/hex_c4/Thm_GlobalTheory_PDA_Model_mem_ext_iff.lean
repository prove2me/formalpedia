-- Prove2me | Theorems.hex_44.hex_c4.Thm_GlobalTheory_PDA_Model_mem_ext_iff
-- name    : GlobalTheory.PDA.Model.mem_ext_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:29.649312+00:00
-- url     : https://prove2.me/theorems/44c46a61-283d-549d-a046-6eda71896cfe
-- title:
--   Model: mem ext iff
-- statement:
--   The Model construction uses the mem ext iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L22-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsStdOfInjective.lean#L22-L50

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

theorem GlobalTheory.PDA.Model.mem_ext_iff (Q : PDPoly B) (p : Q.P) : p ∈ Q.ext J ↔ Q.e.repr p 0 ∈ J := by sorry
