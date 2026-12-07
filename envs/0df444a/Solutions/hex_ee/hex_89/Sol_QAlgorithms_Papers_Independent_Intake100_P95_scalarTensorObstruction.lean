-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.scalarTensorObstruction
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:31:29.966625+00:00
-- url     : https://prove2.me/submissions/95e7fcdf-e92f-4835-8f1d-cc34e0747c27

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Information100.P32 (Op)

private lemma sum_q2 (f : QAlgorithms.Qubits 2 → ℂ) :
    ∑ x, f x = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp
  ring

private lemma q2_cases (P : QAlgorithms.Qubits 2 → Prop)
    (h00 : P ![false, false]) (h01 : P ![false, true]) (h10 : P ![true, false])
    (h11 : P ![true, true]) : ∀ x, P x := by
  intro x
  obtain ⟨⟨a, b⟩, rfl⟩ := (piFinTwoEquiv fun _ => Bool).symm.surjective x
  cases a <;> cases b <;> assumption

private lemma xyz_sq :
    QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1 *
      QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1 =
    (3 : ℂ) • (1 : Op (QAlgorithms.Qubits 2)) -
      (2 : ℂ) • QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1 := by
  ext i j
  revert i j
  refine q2_cases _ ?_ ?_ ?_ ?_ <;> refine q2_cases _ ?_ ?_ ?_ ?_ <;>
  · simp [Matrix.mul_apply, sum_q2, QAlgorithms.Papers.Independent.Intake100.P95.xyz,
      QAlgorithms.kronAll, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Fin.prod_univ_two, funext_iff, Fin.forall_fin_two]
    try ring_nf
    try simp [Complex.I_sq]
    try ring

private lemma xyz_ne :
    QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1 ≠ 0 := by
  intro h
  have := congrFun (congrFun h ![false, false]) ![false, false]
  simp [QAlgorithms.Papers.Independent.Intake100.P95.xyz, QAlgorithms.kronAll,
    QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Fin.prod_univ_two] at this
  try norm_num at this

theorem solution :
    let T : Op (QAlgorithms.Qubits 2) :=
      (-1 / (2 * Real.sqrt 3) : ℂ) • QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1
    T ≠ 0 ∧ ∀ (c : ℂ), c ≠ 0 → ∀ X : (Op (QAlgorithms.Qubits 2))ˣ,
      (X : Op (QAlgorithms.Qubits 2)) * (c • T) *
        ((X⁻¹ : (Op (QAlgorithms.Qubits 2))ˣ) : Op (QAlgorithms.Qubits 2)) ≠ -(c • T) := by
  intro T
  set S := QAlgorithms.Papers.Independent.Intake100.P95.xyz 1 1 1 with hS
  have hk : (-1 / (2 * Real.sqrt 3) : ℂ) ≠ 0 := by
    have : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)).ne'
    field_simp
    norm_num
  refine ⟨smul_ne_zero hk xyz_ne, ?_⟩
  intro c hc X hX
  set d : ℂ := c * (-1 / (2 * Real.sqrt 3) : ℂ)
  have hd : d ≠ 0 := mul_ne_zero hc hk
  have hcT : c • T = d • S := smul_smul _ _ _
  rw [hcT] at hX
  set A : Op (QAlgorithms.Qubits 2) := (X : Op (QAlgorithms.Qubits 2))
  set B : Op (QAlgorithms.Qubits 2) := ((X⁻¹ : (Op (QAlgorithms.Qubits 2))ˣ) : Op (QAlgorithms.Qubits 2))
  have hBA : B * A = 1 := X.inv_mul
  have hAB : A * B = 1 := X.mul_inv
  have h1 : A * S * B = -S := by
    have : d • (A * S * B) = d • (-S) := by
      rw [smul_neg, ← hX]; simp
    exact smul_right_injective _ hd this
  have h2 : A * (S * S) * B = S * S := by
    calc A * (S * S) * B = (A * S * B) * (A * S * B) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc B A, hBA, Matrix.one_mul]
      _ = S * S := by rw [h1, neg_mul_neg]
  rw [show S * S = _ from xyz_sq] at h2
  have h3 : A * ((3 : ℂ) • (1 : Op (QAlgorithms.Qubits 2)) - (2 : ℂ) • S) * B =
      (3 : ℂ) • (1 : Op (QAlgorithms.Qubits 2)) + (2 : ℂ) • S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAB,
      Matrix.mul_smul, Matrix.smul_mul, h1, smul_neg, sub_neg_eq_add]
  rw [h3, sub_eq_add_neg] at h2
  have h4 : (2 : ℂ) • S = -((2 : ℂ) • S) := add_left_cancel h2
  have h5 : (4 : ℂ) • S = 0 := by
    rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]
    nth_rewrite 1 [h4]
    exact neg_add_cancel _
  exact xyz_ne ((smul_eq_zero.1 h5).resolve_left (by norm_num))
