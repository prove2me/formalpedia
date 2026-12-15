-- Prove2me | solution 1 for PhiFourQSim.eq_54
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:38:02.487173+00:00
-- url     : https://prove2.me/submissions/a0a803ac-118f-4932-a8f7-0747496f4ad5

import Mathlib
import Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian
import Definitions.hex_a9.hex_c7.Def_PhiFourQSim_physVol
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_d6.hex_cc.Def_PhiFourQSim_OnSitePotential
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
namespace PhiFourQSim

lemma sum_lb {Ω : Type*} [Fintype Ω] (e : Ω → ℝ) (c : ℝ) (x : Ω) (h : ∀ y, c ≤ e y) :
    e x + ((Fintype.card Ω : ℝ) - 1) * c ≤ ∑ y, e y := by
  classical
  rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ x)]
  have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase x) e c (fun y _ => h y)
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul] at h1
  have hc : 1 ≤ Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨x⟩
  rw [Nat.cast_sub hc, Nat.cast_one] at h1
  linarith

lemma site_lb (m lam t q : ℝ) (hl : 0 < lam) (hq : t ^ 2 ≤ q) :
    lam / 24 * (t + 6 * m / lam) ^ 2 - 3 * m ^ 2 / (2 * lam) ≤ m / 2 * t + lam / 24 * q := by
  have : lam / 24 * (t + 6 * m / lam) ^ 2 - 3 * m ^ 2 / (2 * lam) = m / 2 * t + lam / 24 * t ^ 2 := by
    field_simp; ring
  rw [this]; nlinarith

lemma sq_form (m lam t : ℝ) (hl : 0 < lam) :
    (t + 6 * m / lam) ^ 2 = 24 / lam * (m / 2 * t + lam / 24 * t ^ 2) + 36 * m ^ 2 / lam ^ 2 := by
  field_simp; ring

end PhiFourQSim

open PhiFourQSim in
theorem solution {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (m0sq lam0 : ℝ) (hm : m0sq ≤ 0) (hlam : 0 < lam0) :
    IsLeast (Set.range (onSitePoly m0sq lam0)) (-(3 * m0sq ^ 2 / (2 * lam0))) ∧
    ∀ (a : ℝ) (d : ℕ), 0 < a → ∀ (φ : Ω → K →ₗ[ℂ] K), (∀ x, (φ x).IsSymmetric) →
      ∀ ψ : K, ‖ψ‖ = 1 →
        -3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0) ≤
          expect (∑ x, ((a ^ d : ℝ) : ℂ) • onSitePotential m0sq lam0 (φ x)) ψ := by
  constructor
  · constructor
    · refine ⟨Real.sqrt (-6 * m0sq / lam0), ?_⟩
      have h0 : 0 ≤ -6 * m0sq / lam0 := by
        apply div_nonneg <;> linarith
      have h2 : Real.sqrt (-6 * m0sq / lam0) ^ 2 = -6 * m0sq / lam0 := Real.sq_sqrt h0
      have h4 : Real.sqrt (-6 * m0sq / lam0) ^ 4 = (-6 * m0sq / lam0) ^ 2 := by
        have : Real.sqrt (-6 * m0sq / lam0) ^ 4 = (Real.sqrt (-6 * m0sq / lam0) ^ 2) ^ 2 := by ring
        rw [this, h2]
      simp only [onSitePoly, h4, h2]
      field_simp; ring
    · rintro _ ⟨y, rfl⟩
      have := site_lb m0sq lam0 (y ^ 2) (y ^ 4) hlam (by rw [← pow_mul])
      simp only [onSitePoly]
      have h5 : 0 ≤ lam0 / 24 * (y ^ 2 + 6 * m0sq / lam0) ^ 2 := by positivity
      have e : -(3 * m0sq ^ 2 / (2 * lam0)) = - 3 * m0sq ^ 2 / (2 * lam0) := by ring
      rw [e]
      linarith
  · intro a d ha φ hφ ψ hψ
    have had : 0 < a ^ d := pow_pos ha d
    rw [ex_sum]
    have hsite : ∀ x, a ^ d * (-(3 * m0sq ^ 2 / (2 * lam0))) ≤
        expect (((a ^ d : ℝ) : ℂ) • onSitePotential m0sq lam0 (φ x)) ψ := by
      intro x
      unfold onSitePotential
      rw [ex_smul, ex_add, ex_smul, ex_smul]
      have h4 : expect (φ x ^ 2) ψ ^ 2 ≤ expect (φ x ^ 4) ψ := ex_sq_le _ (hφ x) ψ hψ
      have := site_lb m0sq lam0 _ _ hlam h4
      have h5 : 0 ≤ lam0 / 24 * (expect (φ x ^ 2) ψ + 6 * m0sq / lam0) ^ 2 := by positivity
      apply mul_le_mul_of_nonneg_left _ had.le
      linarith
    have := Finset.card_nsmul_le_sum Finset.univ _ _ (fun x _ => hsite x)
    simp only [Finset.card_univ, nsmul_eq_mul] at this
    unfold physVol
    refine le_trans (le_of_eq ?_) this
    ring
