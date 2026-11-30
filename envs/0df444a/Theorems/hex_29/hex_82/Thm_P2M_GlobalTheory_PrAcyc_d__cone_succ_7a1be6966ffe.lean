-- Prove2me | Theorems.hex_29.hex_82.Thm_P2M_GlobalTheory_PrAcyc_d__cone_succ_7a1be6966ffe
-- name    : P2M_GlobalTheory_PrAcyc_d__cone_succ_7a1be6966ffe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:03.10039+00:00
-- url     : https://prove2.me/theorems/29824f49-a4ec-5779-be80-f9ac5a1db95a
-- title:
--   P2 M Global Theory Pr Acyc d  cone succ 7a1be6966ffe: P2 M Global Theory Pr Acyc d  cone succ 7a1be6966ffe
-- statement:
--   The P2 M Global Theory Pr Acyc d  cone succ 7a1be6966ffe construction uses the P2 M Global Theory Pr Acyc d  cone succ 7a1be6966ffe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L71-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L71-L78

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

theorem P2M_GlobalTheory_PrAcyc_d__cone_succ_7a1be6966ffe {N q r : ℕ} (a : SimplexCategory.mk (q + 1) ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨q + 1 + 1, r, cone a, b⟩ : Pr N) = Finsupp.single (⟨q + 1, r, a, b⟩ : Pr N) 1 -
      ∑ i : Fin (q + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (⟨q + 1, r, cone (SimplexCategory.δ i ≫ a), b⟩ : Pr N) 1 := by sorry

alias «GlobalTheory».«PrAcyc».«d₁_cone_succ» := P2M_GlobalTheory_PrAcyc_d__cone_succ_7a1be6966ffe
