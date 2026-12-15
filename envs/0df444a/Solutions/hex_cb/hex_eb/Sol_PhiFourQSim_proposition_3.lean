-- Prove2me | solution 1 for PhiFourQSim.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:39:30.403722+00:00
-- url     : https://prove2.me/submissions/a8d1b6c3-7c8f-49b4-bf3b-39ab02c8399f

import Mathlib
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian
set_option autoImplicit false
namespace PhiFourQSim

section aux
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma ex_add (A B : K →ₗ[ℂ] K) (ψ : K) : expect (A + B) ψ = expect A ψ + expect B ψ := by
  simp [expect, inner_add_right]

lemma ex_smul (r : ℝ) (A : K →ₗ[ℂ] K) (ψ : K) : expect ((r : ℂ) • A) ψ = r * expect A ψ := by
  simp [expect, inner_smul_right]

lemma ex_sum {ι : Type*} (s : Finset ι) (A : ι → K →ₗ[ℂ] K) (ψ : K) :
    expect (∑ i ∈ s, A i) ψ = ∑ i ∈ s, expect (A i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ex_add, ih]

lemma ex_sq (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) : expect (A ^ 2) ψ = ‖A ψ‖ ^ 2 := by
  have h : inner ℂ ψ ((A ^ 2) ψ) = inner ℂ (A ψ) (A ψ) := by
    rw [pow_two, Module.End.mul_apply]; exact (hA ψ (A ψ)).symm
  simp only [expect, h]
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma sq_symm (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) : (A ^ 2).IsSymmetric := by
  intro x y
  simp only [pow_two, Module.End.mul_apply]
  rw [hA (A x) y, hA x (A y)]

lemma ex_sq_nonneg (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) : 0 ≤ expect (A ^ 2) ψ := by
  rw [ex_sq A hA]; positivity

lemma ex_sq_le (A : K →ₗ[ℂ] K) (hA : A.IsSymmetric) (ψ : K) (hψ : ‖ψ‖ = 1) :
    expect (A ^ 2) ψ ^ 2 ≤ expect (A ^ 4) ψ := by
  have h4 : A ^ 4 = (A ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4, ex_sq _ (sq_symm A hA)]
  have h0 := ex_sq_nonneg A hA ψ
  have h1 : expect (A ^ 2) ψ ≤ ‖(A ^ 2) ψ‖ := by
    calc expect (A ^ 2) ψ = RCLike.re (inner ℂ ψ ((A ^ 2) ψ)) := rfl
      _ ≤ ‖inner ℂ ψ ((A ^ 2) ψ)‖ := RCLike.re_le_norm _
      _ ≤ ‖ψ‖ * ‖(A ^ 2) ψ‖ := norm_inner_le_norm _ _
      _ = ‖(A ^ 2) ψ‖ := by rw [hψ, one_mul]
  nlinarith

lemma gradSq_nonneg {Ω : Type*} [Fintype Ω] {d : ℕ} (φ : Ω → K →ₗ[ℂ] K)
    (hφ : ∀ x, (φ x).IsSymmetric) (c : Ω → Fin d → Ω → ℝ) (x : Ω) (ψ : K) :
    0 ≤ expect (gradSq φ c x) ψ := by
  unfold gradSq
  rw [ex_sum]
  apply Finset.sum_nonneg
  intro j _
  have hB : (gradComp φ c x j).IsSymmetric := by
    intro u v
    simp only [gradComp, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [inner_smul_left, inner_smul_right, hφ y u v]
    simp
  have := ex_sq_nonneg _ hB ψ
  rw [pow_two] at this
  exact this

lemma ham_ex {Ω : Type*} [Fintype Ω] (a : ℝ) (d : ℕ) (m0sq lam0 : ℝ) (φ π : Ω → K →ₗ[ℂ] K)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) :
    expect (hamiltonian a d m0sq lam0 φ π c) ψ = ∑ x, a ^ d *
      (1 / 2 * expect (π x ^ 2) ψ + 1 / 2 * expect (gradSq φ c x) ψ +
        (m0sq / 2 * expect (φ x ^ 2) ψ + lam0 / 24 * expect (φ x ^ 4) ψ)) := by
  unfold hamiltonian onSitePotential
  rw [ex_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e1]
  simp only [ex_add, ex_smul]

end aux
end PhiFourQSim

open PhiFourQSim in
theorem solution {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : 0 < m0sq) (hlam : 0 ≤ lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤ 2 * E / (a ^ d * m0sq) ∧
    expect (π x ^ 2) ψ ≤ 2 * E / a ^ d := by
  have had : 0 < a ^ d := pow_pos ha d
  rw [ham_ex] at hE
  -- each term nonneg
  have hterm : ∀ y, 0 ≤ a ^ d *
      (1 / 2 * expect (π y ^ 2) ψ + 1 / 2 * expect (gradSq φ c y) ψ +
        (m0sq / 2 * expect (φ y ^ 2) ψ + lam0 / 24 * expect (φ y ^ 4) ψ)) := by
    intro y
    have h1 := ex_sq_nonneg _ (hπ y) ψ
    have h2 := gradSq_nonneg φ hφ c y ψ
    have h3 := ex_sq_nonneg _ (hφ y) ψ
    have h4 := ex_sq_nonneg _ (sq_symm _ (hφ y)) ψ
    have h4' : expect (φ y ^ 4) ψ = expect ((φ y ^ 2) ^ 2) ψ := by rw [← pow_mul]
    rw [← h4'] at h4
    positivity
  have hle : ∀ y, a ^ d *
      (1 / 2 * expect (π y ^ 2) ψ + 1 / 2 * expect (gradSq φ c y) ψ +
        (m0sq / 2 * expect (φ y ^ 2) ψ + lam0 / 24 * expect (φ y ^ 4) ψ)) ≤ E := by
    intro y
    refine le_trans ?_ hE
    exact Finset.single_le_sum (f := fun y => a ^ d *
      (1 / 2 * expect (π y ^ 2) ψ + 1 / 2 * expect (gradSq φ c y) ψ +
        (m0sq / 2 * expect (φ y ^ 2) ψ + lam0 / 24 * expect (φ y ^ 4) ψ)))
      (fun y _ => hterm y) (Finset.mem_univ y)
  have h := hle x
  have h1 := ex_sq_nonneg _ (hπ x) ψ
  have h2 := gradSq_nonneg φ hφ c x ψ
  have h3 := ex_sq_nonneg _ (hφ x) ψ
  have h4 := ex_sq_nonneg _ (sq_symm _ (hφ x)) ψ
  have h4' : expect (φ x ^ 4) ψ = expect ((φ x ^ 2) ^ 2) ψ := by rw [← pow_mul]
  rw [← h4'] at h4
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ lam0 / 24 * expect (φ x ^ 4) ψ := by positivity
    nlinarith [mul_nonneg had.le h1, mul_nonneg had.le h2, mul_nonneg had.le this]
  · rw [le_div_iff₀ had]
    have : 0 ≤ m0sq / 2 * expect (φ x ^ 2) ψ := by positivity
    have : 0 ≤ lam0 / 24 * expect (φ x ^ 4) ψ := by positivity
    nlinarith [mul_nonneg had.le h3, mul_nonneg had.le h2, mul_nonneg had.le this,
      mul_nonneg had.le (by positivity : 0 ≤ m0sq / 2 * expect (φ x ^ 2) ψ)]
