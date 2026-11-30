-- Prove2me | Theorems.hex_0b.hex_b5.Thm_P2M_GlobalTheory_PrAcyc_d__zero_070bca9c8cbb
-- name    : P2M_GlobalTheory_PrAcyc_d__zero_070bca9c8cbb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:05.076046+00:00
-- url     : https://prove2.me/theorems/0bb54bf8-728d-5fc2-aff8-2d6c06e9e168
-- title:
--   P2 M Global Theory Pr Acyc d  zero 070bca9c8cbb: P2 M Global Theory Pr Acyc d  zero 070bca9c8cbb
-- statement:
--   The P2 M Global Theory Pr Acyc d  zero 070bca9c8cbb construction uses the P2 M Global Theory Pr Acyc d  zero 070bca9c8cbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L49-L50

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_19.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardSimplexFacePairsAcyclicPositiveDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PrAcyc

theorem P2M_GlobalTheory_PrAcyc_d__zero_070bca9c8cbb {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨0, r, a, b⟩ : Pr N) = 0 := by sorry

alias «GlobalTheory».«PrAcyc».«d₁_zero» := P2M_GlobalTheory_PrAcyc_d__zero_070bca9c8cbb
