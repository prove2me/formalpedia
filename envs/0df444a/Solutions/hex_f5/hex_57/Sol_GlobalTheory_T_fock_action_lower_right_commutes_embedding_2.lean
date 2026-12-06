-- Prove2me | solution 2 for GlobalTheory.T.fock_action_lower_right_commutes_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:54.043111+00:00
-- url     : https://prove2.me/submissions/55c34596-e69c-42ee-8b21-10fef4a9ff65

import Mathlib
import Definitions.hex_45.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerRightCommutesEmbedding
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_50.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerRightCommutesEmbeddingStatement
import Theorems.hex_b4.hex_4b.Thm_GlobalTheory_CharPair_fockAct1_inr_inr_embR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (b b' : Fin Q) (G : Mdl P Q), fockAct1 P Q R 0 (Eab (Sum.inr b) (Sum.inr b')) (embR P Q R h k G) = embR P Q R h k (opR P Q R k (Sum.inr b) (Sum.inr b') G) := by
  first | exact @GlobalTheory.CharPair.fockAct1_inr_inr_embR | exact GlobalTheory.CharPair.fockAct1_inr_inr_embR | (intros; apply GlobalTheory.CharPair.fockAct1_inr_inr_embR <;> assumption)
end _root_.GlobalTheory.T
