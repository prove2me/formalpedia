-- Prove2me | solution 1 for IQCAlg.Main.eucl_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:11.708358+00:00
-- url     : https://prove2.me/submissions/839108d8-de74-4557-87a4-b34bbebc3007

import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Matrix IQCAlg.Main
open scoped BigOperators

private lemma sandwich_qf {ι : Type*} [Fintype ι]
    (U D : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Uᵀ * D * U) *ᵥ v) = (U *ᵥ v) ⬝ᵥ (D *ᵥ (U *ᵥ v)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma spectral_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (v : ι → ℝ) :
    ∃ y : ι → ℝ,
      v ⬝ᵥ v = ∑ i, (y i) ^ 2 ∧
      qf P v = ∑ i, hP.eigenvalues i * (y i) ^ 2 := by
  let U : Matrix ι ι ℝ := hP.eigenvectorUnitary
  let y : ι → ℝ := Uᵀ *ᵥ v
  have hU : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      (Unitary.coe_mul_star_self hP.eigenvectorUnitary)
  have hd : P = U * diagonal hP.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hP.spectral_theorem
  have hnorm : v ⬝ᵥ v = y ⬝ᵥ y := by
    simpa only [transpose_transpose, mul_one, hU, one_mulVec] using
      (sandwich_qf Uᵀ (1 : Matrix ι ι ℝ) v)
  have hquad : qf P v = y ⬝ᵥ (diagonal hP.eigenvalues *ᵥ y) := by
    calc
      qf P v = v ⬝ᵥ ((U * diagonal hP.eigenvalues * Uᵀ) *ᵥ v) :=
        congrArg (fun T : Matrix ι ι ℝ => v ⬝ᵥ (T *ᵥ v)) hd
      _ = y ⬝ᵥ (diagonal hP.eigenvalues *ᵥ y) := by
        simpa only [transpose_transpose] using
          (sandwich_qf Uᵀ (diagonal hP.eigenvalues) v)
  refine ⟨y, ?_, ?_⟩
  · rw [hnorm]
    simp only [dotProduct, pow_two]
  · rw [hquad]
    simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma spectral_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.IsHermitian) (v : ι → ℝ) :
    (⨅ i, hP.eigenvalues i) * (v ⬝ᵥ v) ≤ qf P v ∧
      qf P v ≤ (⨆ i, hP.eigenvalues i) * (v ⬝ᵥ v) := by
  obtain ⟨y, hnorm, hquad⟩ := spectral_coordinates P hP v
  rw [hnorm, hquad]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (ciInf_le (Set.finite_range hP.eigenvalues).bddBelow i) (sq_nonneg _)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (le_ciSup (Set.finite_range hP.eigenvalues).bddAbove i) (sq_nonneg _)

private lemma self_dot_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma sqrt_weighted_bound (m M r a b : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : m * a ≤ r ^ 2 * (M * b)) :
    Real.sqrt a ≤ Real.sqrt (M / m) * r * Real.sqrt b := by
  have hratio : 0 ≤ M / m := div_nonneg hM hm.le
  have hright : 0 ≤ Real.sqrt (M / m) * r * Real.sqrt b :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr) (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg a) hright).mp
  rw [Real.sq_sqrt ha, mul_pow, mul_pow, Real.sq_sqrt hratio, Real.sq_sqrt hb]
  apply (mul_le_mul_iff_of_pos_left hm).mp
  have hcancel : m * (M / m) = M := by
    rw [mul_comm]
    exact div_mul_cancel₀ M (ne_of_gt hm)
  calc
    m * a ≤ r ^ 2 * (M * b) := h
    _ = (m * (M / m)) * r ^ 2 * b := by rw [hcancel]; ring
    _ = m * ((M / m) * r ^ 2 * b) := by ring

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (x : ℕ → ι → ℝ) (xs : ι → ℝ)
    (hV : ∀ k : ℕ, qf P (x k - xs) ≤ ρ ^ (2 * k) * qf P (x 0 - xs)) :
    ∀ k : ℕ, norm2 (x k - xs) ≤
      Real.sqrt (condNum P hP.isHermitian) * ρ ^ k * norm2 (x 0 - xs) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      letI : IsEmpty ι := hι
      intro k
      simp [norm2, dotProduct]
  | inr hι =>
      letI : Nonempty ι := hι
      let m : ℝ := ⨅ i, hP.isHermitian.eigenvalues i
      let M : ℝ := ⨆ i, hP.isHermitian.eigenvalues i
      have hm : 0 < m := by
        obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := hP.isHermitian.eigenvalues)
        change 0 < ⨅ i, hP.isHermitian.eigenvalues i
        rw [← hi]
        exact hP.eigenvalues_pos i
      have hM : 0 ≤ M := by
        obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := hP.isHermitian.eigenvalues)
        change 0 ≤ ⨆ i, hP.isHermitian.eigenvalues i
        rw [← hi]
        exact (hP.eigenvalues_pos i).le
      intro k
      have hlow := (spectral_bounds P hP.isHermitian (x k - xs)).1
      have hupp := (spectral_bounds P hP.isHermitian (x 0 - xs)).2
      have hpow : ρ ^ (2 * k) = (ρ ^ k) ^ 2 := by
        rw [Nat.mul_comm 2 k, pow_mul]
      have hbound :
          m * ((x k - xs) ⬝ᵥ (x k - xs)) ≤
            (ρ ^ k) ^ 2 * (M * ((x 0 - xs) ⬝ᵥ (x 0 - xs))) := by
        calc
          m * ((x k - xs) ⬝ᵥ (x k - xs)) ≤ qf P (x k - xs) := hlow
          _ ≤ ρ ^ (2 * k) * qf P (x 0 - xs) := hV k
          _ ≤ ρ ^ (2 * k) * (M * ((x 0 - xs) ⬝ᵥ (x 0 - xs))) :=
            mul_le_mul_of_nonneg_left hupp (pow_nonneg hρ _)
          _ = (ρ ^ k) ^ 2 * (M * ((x 0 - xs) ⬝ᵥ (x 0 - xs))) := by rw [hpow]
      change Real.sqrt ((x k - xs) ⬝ᵥ (x k - xs)) ≤
        Real.sqrt (M / m) * ρ ^ k * Real.sqrt ((x 0 - xs) ⬝ᵥ (x 0 - xs))
      exact sqrt_weighted_bound m M (ρ ^ k)
        ((x k - xs) ⬝ᵥ (x k - xs)) ((x 0 - xs) ⬝ᵥ (x 0 - xs))
        hm hM (pow_nonneg hρ k) (self_dot_nonneg _) (self_dot_nonneg _) hbound

#print axioms solution
