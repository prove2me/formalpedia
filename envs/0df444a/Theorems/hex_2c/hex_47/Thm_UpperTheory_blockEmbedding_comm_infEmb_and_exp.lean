-- Prove2me | Theorems.hex_2c.hex_47.Thm_UpperTheory_blockEmbedding_comm_infEmb_and_exp
-- name    : UpperTheory.blockEmbedding_comm_infEmb_and_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:44:10.335956+00:00
-- url     : https://prove2.me/theorems/2c47634b-64fd-59a0-8685-280b3922b4f1
-- title:
--   Upper Theory: block Embedding comm inf Emb and exp
-- statement:
--   The Upper Theory construction uses the block Embedding comm inf Emb and exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BlockEmbeddingCommInfEmbAndExp.lean#L57-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/BlockEmbeddingCommInfEmbAndExp.lean#L57-L75

import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_44.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_BlockEmbeddingCommInfEmbAndExp
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Af.Fin
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.blockEmbedding_comm_infEmb_and_exp :
    ∀ (K : Type) [Field K] [NumberField K] (a n : ℕ) (e : Fin a ↪ Fin n), (∀ x, emb e (infEmb K a x) = infEmb K n (embArch e x)) ∧ ∀ Y : Matrix (Fin a) (Fin a) (mixedSpace K), embArch e ((isExpLieAlgebra K a).expG ((isExpLieAlgebra K a).ofLie (toLie K a Y))) = (isExpLieAlgebra K n).expG ((isExpLieAlgebra K n).ofLie (toLie K n (ext0 e Y))) := by sorry
