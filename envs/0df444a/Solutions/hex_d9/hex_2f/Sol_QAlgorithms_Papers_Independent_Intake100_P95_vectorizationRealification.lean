-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.vectorizationRealification
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:30:30.522973+00:00
-- url     : https://prove2.me/submissions/e91bc567-b500-407b-a739-1fb197a15905

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95
open QAlgorithms.Papers.Independent.Information100.P32 (Op)

lemma vr_real_mulVec {κ : Type*} [Fintype κ] (B : Matrix κ κ ℂ) (v : κ → ℂ) :
    (fun q : Bool × κ => if q.1 then ((B.mulVec v) q.2).im else ((B.mulVec v) q.2).re) =
      (realRepresentation B).mulVec
        (fun q : Bool × κ => if q.1 then (v q.2).im else (v q.2).re) := by
  funext ⟨b, i⟩
  cases b <;>
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, realRepresentation,
    Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] <;>
  ring

theorem solution {n : ℕ} (hn : 0 < n) :
    (∀ K1 K2 M : Op (QAlgorithms.Qubits n),
      Matrix.vec (K1 * M * K2) =
        (Matrix.kronecker K2.transpose K1).mulVec (Matrix.vec M)) ∧
    (∀ K1 K2 M : Op (QAlgorithms.Qubits n),
      realVec (K1 * M * K2) =
        (realRepresentation (Matrix.kronecker K2.transpose K1)).mulVec (realVec M)) ∧
    (∀ M : Op (QAlgorithms.Qubits n), realVec M.conjTranspose = adjoiningReal.mulVec (realVec M)) ∧
    (¬ ∃ B : Matrix (QAlgorithms.Qubits n × QAlgorithms.Qubits n)
      (QAlgorithms.Qubits n × QAlgorithms.Qubits n) ℂ,
      ∀ M : Op (QAlgorithms.Qubits n), B.mulVec (Matrix.vec M) = Matrix.vec M.conjTranspose) := by
  have h1 : ∀ K1 K2 M : Op (QAlgorithms.Qubits n),
      Matrix.vec (K1 * M * K2) =
        (Matrix.kronecker K2.transpose K1).mulVec (Matrix.vec M) := by
    intro K1 K2 M
    rw [show Matrix.kronecker K2.transpose K1 = Matrix.kroneckerMap (· * ·) K2.transpose K1 from rfl,
      Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro K1 K2 M
    have := vr_real_mulVec (Matrix.kronecker K2.transpose K1) (Matrix.vec M)
    rw [← h1] at this
    exact this
  · intro M
    funext ⟨b, a, c⟩
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (b, c, a)]
    · cases b <;> simp [realVec, adjoiningReal]
    · rintro ⟨b', c', a'⟩ _ hne
      simp only [adjoiningReal]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2, h3⟩
      exact hne (by simp_all)
    · simp
  · rintro ⟨B, hB⟩
    have e1 := hB 1
    have e2 := hB (Complex.I • (1 : Op (QAlgorithms.Qubits n)))
    have hv : Matrix.vec (Complex.I • (1 : Op (QAlgorithms.Qubits n))) =
        Complex.I • Matrix.vec 1 := rfl
    rw [hv, Matrix.mulVec_smul, e1, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at e2
    have := congrFun e2 (default, default)
    have h := congrArg Complex.im (by simpa using this : Complex.I = -Complex.I)
    norm_num at h
