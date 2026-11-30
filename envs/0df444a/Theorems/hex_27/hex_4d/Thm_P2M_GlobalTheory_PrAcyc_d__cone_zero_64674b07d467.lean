-- Prove2me | Theorems.hex_27.hex_4d.Thm_P2M_GlobalTheory_PrAcyc_d__cone_zero_64674b07d467
-- name    : P2M_GlobalTheory_PrAcyc_d__cone_zero_64674b07d467
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:04.835578+00:00
-- url     : https://prove2.me/theorems/274de3f7-78e3-51ee-88b9-eaf0e18bf09e
-- title:
--   P2 M Global Theory Pr Acyc d  cone zero 64674b07d467: P2 M Global Theory Pr Acyc d  cone zero 64674b07d467
-- statement:
--   The P2 M Global Theory Pr Acyc d  cone zero 64674b07d467 construction uses the P2 M Global Theory Pr Acyc d  cone zero 64674b07d467 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardSimplexFacePairsAcyclicPositiveDegree.lean#L80-L83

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

theorem P2M_GlobalTheory_PrAcyc_d__cone_zero_64674b07d467 {N r : ℕ} (a : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) (b : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨0 + 1, r, cone a, b⟩ : Pr N) = Finsupp.single (⟨0, r, a, b⟩ : Pr N) 1 - Finsupp.single (⟨0, r, v0 N, b⟩ : Pr N) 1 := by sorry

alias «GlobalTheory».«PrAcyc».«d₁_cone_zero» := P2M_GlobalTheory_PrAcyc_d__cone_zero_64674b07d467
