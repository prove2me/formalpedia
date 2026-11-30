-- Prove2me | solution 1 for GlobalTheory.DetInv.ScalarEx.det_add_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:12.878073+00:00
-- url     : https://prove2.me/submissions/c2f20a0c-5d97-432d-919d-fadba9b03c37

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.ScalarEx
namespace GlobalTheory.DetInv.ScalarEx
theorem _root_.solution {C : Type} [Field C] {N : ℕ} (S : Fin N → Prop) [DecidablePred S]
    (W : Submodule C (Fin N → C)) (hW : Module.finrank C W = Fintype.card {i // S i})
    (r s : Fin N → Fin N → C) (hr : ∀ i, S i → r i ∈ W) (hd0 : ∀ i, S i → s i = r i)
    (hd : ∀ i, ¬ S i → s i - r i ∈ W) :
    (Matrix.of s).det = (Matrix.of r).det := by
  classical
  by_cases hli : LinearIndependent C (fun i : {i // S i} => r i)
  · have hspan : Submodule.span C (Set.range (fun i : {i // S i} => r i)) = W := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hr i i.2
      · rw [finrank_span_eq_card hli, hW]
    have hc : ∀ j, ∃ c : {i // S i} → C, (S j → c = 0) ∧ ∑ i, c i • r i = s j - r j := by
      intro j
      by_cases hj : S j
      · exact ⟨0, fun _ => rfl, by simp [hd0 j hj]⟩
      · have h1 := hd j hj
        rw [← hspan] at h1
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 h1
        exact ⟨c, fun h => absurd h hj, hc⟩
    choose c hc0 hc using hc
    let Q : Matrix {i // S i} (Fin N) C := Matrix.of fun i l => if i.1 = l then 1 else 0
    have hQ : ∀ {κ : Type} (M : Matrix (Fin N) κ C) (i : {i // S i}) (k : κ),
        (Q * M) i k = M i k := by
      intro κ M i k
      simp [Q, Matrix.mul_apply]
    have h1 : Matrix.of s = (1 + Matrix.of c * Q) * Matrix.of r := by
      ext j k
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.mul_apply]
      have h2 := congrFun (hc j) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h2
      simp only [hQ, Matrix.of_apply, h2]
      ring
    have h2 : Q * Matrix.of c = 0 := by
      ext i k
      rw [hQ]
      simp [hc0 i.1 i.2]
    rw [h1, Matrix.det_mul, Matrix.det_one_add_mul_comm, h2]
    simp
  · have h1 : (Matrix.of r).det = 0 := by
      by_contra h
      exact hli ((Matrix.linearIndependent_rows_of_det_ne_zero h).comp _ Subtype.val_injective)
    have h2 : (Matrix.of s).det = 0 := by
      by_contra h
      have h3 := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp _
        (Subtype.val_injective (p := S))
      apply hli
      have h4 : (fun i : {i // S i} => r i) = (fun i => Matrix.of s i) ∘ Subtype.val :=
        funext fun i => (hd0 i.1 i.2).symm
      rw [h4]
      exact h3
    rw [h1, h2]
end GlobalTheory.DetInv.ScalarEx
