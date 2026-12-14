-- Prove2me | solution 1 for QRepeaterBench.Dephasing.eq_92
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:32:22.385126+00:00
-- url     : https://prove2.me/submissions/e661dd72-77e2-4b1f-8758-bfc647d31be7

import Mathlib
import Definitions.hex_54.hex_ab.Def_QRepeaterBench_Dephasing_Model

open scoped Matrix ENNReal
open QRepeaterBench.Dephasing
open scoped ComplexOrder

theorem w14_QRepeaterBench_Dephasing_eq_92_weight_sum (d : ℕ) [NeZero d] (p : ℝ) : ∑ m : Fin d, weight d p m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  have h := add_pow p (1 - p) k
  simp only [add_sub_cancel, one_pow] at h
  show ∑ m : Fin (k+1), ((k + 1 - 1).choose (m:ℕ) : ℝ) * p ^ (m:ℕ) * (1 - p) ^ (k + 1 - 1 - (m:ℕ)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun m => ((k + 1 - 1).choose m : ℝ) * p ^ m * (1 - p) ^ (k + 1 - 1 - m)) (k + 1)]
  refine (Finset.sum_congr rfl ?_).trans h.symm
  intro m _
  simp only [Nat.add_sub_cancel]
  ring

theorem w14_QRepeaterBench_Dephasing_eq_92_norm_omega (d : ℕ) : ‖omega d‖ = 1 := by
  unfold omega
  rw [Complex.norm_exp]
  simp

theorem w14_QRepeaterBench_Dephasing_eq_92_deph (d : ℕ) [NeZero d] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin d) :
    dephasing d p (Matrix.single i i (1 : ℂ)) = Matrix.single i i (1 : ℂ) := by
  have hw : ∀ m, 0 ≤ weight d p m := fun m => by
    unfold weight
    have : 0 ≤ 1 - p := by linarith
    positivity
  unfold dephasing QAlgorithms.krausApply krausOp
  have key : ∀ m : Fin d, ((Real.sqrt (weight d p m) : ℝ) : ℂ) • Zop d ^ (m : ℕ) * Matrix.single i i (1 : ℂ) *
      (((Real.sqrt (weight d p m) : ℝ) : ℂ) • Zop d ^ (m : ℕ))ᴴ = ((weight d p m : ℝ) : ℂ) • Matrix.single i i (1 : ℂ) := by
    intro m
    unfold Zop
    rw [Matrix.diagonal_pow, Matrix.conjTranspose_smul, Matrix.diagonal_conjTranspose]
    ext a b
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.single_apply, smul_eq_mul, Pi.pow_apply, Pi.star_apply]
    by_cases h : i = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := h
      simp only [and_self, if_true, mul_one]
      have h1 : (star ((Real.sqrt (weight d p m) : ℝ) : ℂ)) * ((Real.sqrt (weight d p m) : ℝ) : ℂ) = (weight d p m : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw m)]
      have h2 : (omega d ^ (i : ℕ)) ^ (m : ℕ) * star ((omega d ^ (i : ℕ)) ^ (m : ℕ)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp [w14_QRepeaterBench_Dephasing_eq_92_norm_omega]
      calc _ = (star ((Real.sqrt (weight d p m) : ℝ) : ℂ) * ((Real.sqrt (weight d p m) : ℝ) : ℂ)) *
            ((omega d ^ (i : ℕ)) ^ (m : ℕ) * star ((omega d ^ (i : ℕ)) ^ (m : ℕ))) := by ring
        _ = _ := by rw [h1, h2, mul_one]
    · simp [h]
  rw [Finset.sum_congr rfl (fun m _ => key m), ← Finset.sum_smul, ← Complex.ofReal_sum, w14_QRepeaterBench_Dephasing_eq_92_weight_sum]
  simp

theorem solution (d : ℕ) [NeZero d] (hd : 2 ≤ d) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : sigmaTilde d p = ∑ i : Fin d, ∑ m : Fin d, ((weight d p m : ℂ) / (d : ℂ)) • Matrix.kronecker (Matrix.single i i (1 : ℂ)) (Matrix.single i i (1 : ℂ)) ∧ sigmaTilde d p = ∑ i : Fin d, ((d : ℂ)⁻¹) • Matrix.kronecker (Matrix.single i i (1 : ℂ)) (Matrix.single i i (1 : ℂ)) ∧ QAlgorithms.Entanglement.IsSeparableDensity (sigmaTilde d p) := by
  have h2 : sigmaTilde d p = ∑ i : Fin d, ((d : ℂ)⁻¹) • Matrix.kronecker (Matrix.single i i (1 : ℂ)) (Matrix.single i i (1 : ℂ)) := by
    unfold sigmaTilde
    exact Finset.sum_congr rfl (fun i _ => by rw [w14_QRepeaterBench_Dephasing_eq_92_deph d p hp0 hp1 i])
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨?_, h2, ?_⟩
  · rw [h2]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, ← Finset.sum_div, ← Complex.ofReal_sum, w14_QRepeaterBench_Dephasing_eq_92_weight_sum]
    simp
  · refine ⟨d, fun _ => (d : ℝ)⁻¹, fun i => Matrix.single i i 1, fun i => Matrix.single i i 1, ?_, ?_, ?_, ?_⟩
    · intro j; positivity
    · simp [hd0]
    · intro j
      have : QAlgorithms.IsDensityMatrix (Matrix.single j j (1 : ℂ)) := by
        refine ⟨?_, by simp⟩
        have : Matrix.single j j (1 : ℂ) = Matrix.diagonal (fun k => if k = j then (1:ℂ) else 0) := by
          ext a b
          simp only [Matrix.single_apply, Matrix.diagonal_apply]
          by_cases h1 : j = a <;> by_cases h2 : a = b <;> simp_all [eq_comm]
        rw [this]
        apply Matrix.PosSemidef.diagonal
        intro k
        simp only [Pi.zero_apply]
        split_ifs <;> simp
      exact ⟨this, this⟩
    · rw [h2]; simp
