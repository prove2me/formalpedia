-- Prove2me | solution 1 for GlobalTheory.T.algEquiv_matrix_glue_crt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:37:48.8728+00:00
-- url     : https://prove2.me/submissions/88c3ced5-6bf7-4c57-bc7d-a74dd0f5b1af

import Mathlib
import Definitions.hex_9b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrt
import Mathlib
import Definitions.hex_23.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgEquivMatrixGlueCrtStatement
import Theorems.hex_da.hex_d6.Thm_GlobalTheory_matrix_glue_crt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Function
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A Λ : Type) [CommRing A] [Ring Λ] [Algebra A Λ] (ι : Type) [Fintype ι] (I : ι → Ideal A), Pairwise (IsCoprime on I) → ⨅ i, I i = ⊥ → ∀ (n : ℕ), (∀ i, Nonempty ((A ⧸ I i) ⊗[A] Λ ≃ₐ[A ⧸ I i] Matrix (Fin n) (Fin n) (A ⧸ I i))) → Nonempty (Λ ≃ₐ[A] Matrix (Fin n) (Fin n) A) := by
  first | (exact @GlobalTheory.matrix_glue_crt) | (exact GlobalTheory.matrix_glue_crt) | (intros; apply GlobalTheory.matrix_glue_crt  <;> assumption)
end _root_.GlobalTheory.T
