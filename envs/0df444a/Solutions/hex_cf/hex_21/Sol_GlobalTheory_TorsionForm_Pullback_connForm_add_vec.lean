-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.connForm_add_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:35:06.859928+00:00
-- url     : https://prove2.me/submissions/b7a76022-9532-462b-94da-c16c41bb15ce

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Theorems.hex_eb.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_dbar_add_vector_scalar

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (b v v' : E) (w : Ext (n + n + g)) :
    connForm τ b (v + v') w = connForm τ b v w + connForm τ b v' w := by
  unfold connForm
  have e : (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b (v + v')) =
      (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v) +
        Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v' := by
    ext a e; simp [dbar_add_vector_scalar]
  rw [e, Matrix.add_mul]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
end GlobalTheory.TorsionForm.Pullback
