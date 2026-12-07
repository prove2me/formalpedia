-- Prove2me | solution 1 for EFI1PRS.Uniform.quantum_one_time_pad
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:05:14.951365+00:00
-- url     : https://prove2.me/submissions/2cfa5fd8-5dc3-4e17-b1f3-bd15557746d4

import Definitions.hex_4a.hex_c3.Def_EFI1PRS_Uniform_Generator

noncomputable section
namespace EFI1PRS.Uniform
open QAlgorithms
open scoped BigOperators Matrix ComplexConjugate
attribute [local instance] Classical.propDecidable Classical.decEq

namespace QOTPAux

/-- The single-qubit Pauli `X^b Z^c`. -/
def q1 (p : Bool × Bool) : Matrix Bool Bool ℂ :=
  (if p.1 then pauliX else 1) * (if p.2 then pauliZ else 1)

/-- Single-qubit twirl kernel: `∑_{b,c} (X^b Z^c)_{x y} conj (X^b Z^c)_{x' y'} = 2 δ_{x x'} δ_{y y'}`. -/
theorem q1_sum (x y x' y' : Bool) :
    ∑ p : Bool × Bool, q1 p x y * conj (q1 p x' y') =
      if x = x' ∧ y = y' then 2 else 0 := by
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [q1, Fintype.sum_prod_type, pauliX, pauliZ, Matrix.mul_apply] <;>
    norm_num

theorem pauliMask_eq {d : ℕ} (u v : Qubits d) (x y : Qubits d) :
    pauliMask u v x y = ∏ j, q1 (u j, v j) (x j) (y j) := rfl

/-- `d`-qubit twirl kernel. -/
theorem mask_sum {d : ℕ} (x y x' y' : Qubits d) :
    ∑ u : Qubits d, ∑ v : Qubits d, pauliMask u v x y * conj (pauliMask u v x' y') =
      if x = x' ∧ y = y' then (2 : ℂ) ^ d else 0 := by
  have h1 : ∑ u : Qubits d, ∑ v : Qubits d, pauliMask u v x y * conj (pauliMask u v x' y') =
      ∑ w : Fin d → Bool × Bool,
        ∏ j, (q1 (w j) (x j) (y j) * conj (q1 (w j) (x' j) (y' j))) := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Bool) (fun _ => Bool)).symm _ _ ?_
    rintro ⟨u, v⟩
    simp only [pauliMask_eq, map_prod, ← Finset.prod_mul_distrib]
    rfl
  rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Bool × Bool)))
    (fun j p => q1 p (x j) (y j) * conj (q1 p (x' j) (y' j)))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp only [q1_sum]
  by_cases h : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ j, ¬ (x j = x' j ∧ y j = y' j) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun j => (hc j).1, funext fun j => (hc j).2⟩
    obtain ⟨j, hj⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem conj_apply {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix B B ℂ) (Y : Matrix (A × B) (A × B) ℂ) (a a' : A) (x x' : B) :
    (Matrix.kronecker (1 : Matrix A A ℂ) M * Y * (Matrix.kronecker (1 : Matrix A A ℂ) M)ᴴ)
        (a, x) (a', x') =
      ∑ y, ∑ y', M x y * conj (M x' y') * Y (a, y) (a', y') := by
  have hK : ∀ p q : A × B, Matrix.kronecker (1 : Matrix A A ℂ) M p q =
      if p.1 = q.1 then M p.2 q.2 else 0 := by
    intro p q
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hin : ∀ y', ∑ b, ∑ y, (if a = b then M x y else 0) * Y (b, y) (a', y') =
      ∑ y, M x y * Y (a, y) (a', y') := by
    intro y'
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [hin, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  simp only [RCLike.star_def]
  ring

end QOTPAux

end EFI1PRS.Uniform

open EFI1PRS.Uniform QAlgorithms in
open scoped BigOperators Matrix ComplexConjugate in
attribute [local instance] Classical.propDecidable Classical.decEq in
theorem solution {A : Type*} [Fintype A] [Nonempty A]
    (d : ℕ) (Y : Matrix (A × Qubits d) (A × Qubits d) ℂ) (hY : IsDensityMatrix Y) :
    ((4 : ℂ)^d)⁻¹ • (∑ u : Qubits d, ∑ v : Qubits d,
      let P := Matrix.kronecker (1 : Matrix A A ℂ) (pauliMask u v)
      P * Y * Pᴴ) = Matrix.kronecker (traceRight Y) (maximallyMixed d) := by
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, QOTPAux.conj_apply, smul_eq_mul]
  have h : ∑ u : Qubits d, ∑ v : Qubits d, ∑ y, ∑ y',
        pauliMask u v x y * conj (pauliMask u v x' y') * Y (a, y) (a', y') =
      ∑ y, ∑ y', (if x = x' ∧ y = y' then (2 : ℂ) ^ d else 0) * Y (a, y) (a', y') := by
    simp only [← QOTPAux.mask_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, traceRight, Matrix.of_apply,
    maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h4 : (4 : ℂ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℂ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hx : x = x'
  · subst hx
    simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.mul_sum, mul_one]
    rw [h4]; field_simp
  · simp [hx]

end
