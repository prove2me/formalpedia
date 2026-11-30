-- Prove2me | Theorems.hex_46.hex_cb.Thm_P2M_GlobalTheory_PrAcyc_d__succ_7a81d8c385e8
-- name    : P2M_GlobalTheory_PrAcyc_d__succ_7a81d8c385e8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:16:11.060178+00:00
-- url     : https://prove2.me/theorems/46cb6ea7-1f2e-5c85-81dd-6b9b41f4cf5e
-- title:
--   P2 M Global Theory Pr Acyc d  succ 7a81d8c385e8: P2 M Global Theory Pr Acyc d  succ 7a81d8c385e8
-- statement:
--   The P2 M Global Theory Pr Acyc d  succ 7a81d8c385e8 construction uses the P2 M Global Theory Pr Acyc d  succ 7a81d8c385e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L55-L59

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

theorem P2M_GlobalTheory_PrAcyc_d__succ_7a81d8c385e8 {N p r : ℕ} (a : SimplexCategory.mk (p + 1) ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨p + 1, r, a, b⟩ : Pr N) =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (⟨p, r, SimplexCategory.δ i ≫ a, b⟩ : Pr N) 1 := by sorry

alias «GlobalTheory».«PrAcyc».«d₁_succ» := P2M_GlobalTheory_PrAcyc_d__succ_7a81d8c385e8
