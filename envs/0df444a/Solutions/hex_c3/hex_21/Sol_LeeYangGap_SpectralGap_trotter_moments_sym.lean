-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotter_moments_sym
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:17:49.428468+00:00
-- url     : https://prove2.me/submissions/b1f7a1cc-b3d2-467e-a5a2-e2b15ae4839a

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace TSMom

theorem Z_diag {n : ℕ} (i : Fin n) :
    (Z i : QOp n) = Matrix.diagonal (fun x => DrezetGHZ.pauliZ (x i) (x i)) := by
  ext x y
  simp only [Z, atSite, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact hxy (funext hc)
    by_cases hji : j = i
    · subst hji
      have : DrezetGHZ.pauliZ (x j) (y j) = 0 := by
        revert hj; unfold DrezetGHZ.pauliZ
        rcases Fin.exists_fin_two.mp ⟨x j, rfl⟩ with h1 | h1 <;>
        rcases Fin.exists_fin_two.mp ⟨y j, rfl⟩ with h2 | h2 <;> simp [h1, h2]
      simp [this]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hj]), mul_zero]

theorem fieldSum_diag (n : ℕ) : ∃ d : Config n → ℂ, fieldSum n = Matrix.diagonal d := by
  refine ⟨fun x => ∑ i : Fin n, DrezetGHZ.pauliZ (x i) (x i), ?_⟩
  unfold fieldSum
  simp_rw [Z_diag]
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem exp_field_diag {n : ℕ} (c : ℂ) :
    ∃ d : Config n → ℂ, mexp (c • fieldSum n) = Matrix.diagonal d := by
  obtain ⟨d, hd⟩ := fieldSum_diag n
  refine ⟨NormedSpace.exp (c • d), ?_⟩
  rw [hd, ← Matrix.diagonal_smul]
  exact Matrix.exp_diagonal _

theorem conj_pow' {ι : Type*} [Fintype ι] [DecidableEq ι] (X A : Matrix ι ι ℂ)
    (h1 : X⁻¹ * X = 1) (h2 : X * X⁻¹ = 1) (k : ℕ) :
    (X * A * X⁻¹) ^ k = X * A ^ k * X⁻¹ := by
  induction k with
  | zero => simp [h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc X * A ^ k * X⁻¹ * (X * A * X⁻¹) = X * A ^ k * (X⁻¹ * X) * A * X⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = X * (A ^ k * A) * X⁻¹ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem trace_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (X A : Matrix ι ι ℂ)
    (h1 : X⁻¹ * X = 1) : Matrix.trace (X * A * X⁻¹) = Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem trace4 {ι : Type*} [Fintype ι] [DecidableEq ι] (X A B C D : Matrix ι ι ℂ)
    (h1 : X⁻¹ * X = 1) :
    Matrix.trace (X * A * X⁻¹ * (X * B * X⁻¹) * (X * C * X⁻¹) * (X * D * X⁻¹)) =
      Matrix.trace (A * B * C * D) := by
  have : X * A * X⁻¹ * (X * B * X⁻¹) * (X * C * X⁻¹) * (X * D * X⁻¹) =
      X * (A * (X⁻¹ * X) * B * (X⁻¹ * X) * C * (X⁻¹ * X) * D) * X⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [this, h1]
  simp only [Matrix.mul_one]
  exact trace_conj X _ h1

end TSMom

open TSMom in
theorem solution {n : ℕ} (B : System n) (h β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (S : Finset (Fin n)) (k : ℕ) (hk : k ≤ M) :
    trotterMomentOne B h β M S =
        Matrix.trace (zProduct S * (trotterSym B h (stepSize β M)) ^ M) /
          Matrix.trace ((trotterSym B h (stepSize β M)) ^ M) ∧
    trotterMomentTwo B h β M S k =
        Matrix.trace (zProduct S * (trotterSym B h (stepSize β M)) ^ k * zProduct S *
            (trotterSym B h (stepSize β M)) ^ (M - k)) /
          Matrix.trace ((trotterSym B h (stepSize β M)) ^ M) := by
  set ε := stepSize β M with hε
  set L := layerL B ε with hL
  set E := mexp ((ε * h / 2 : ℂ) • fieldSum n) with hE
  set R := trotterSym B h ε with hR
  set Zs := zProduct S with hZs
  have hLu : IsUnit L := by
    rw [hL, layerL]
    apply List.prod_isUnit
    intro m hm
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hm
    exact Matrix.isUnit_exp _
  have hEu : IsUnit E := Matrix.isUnit_exp _
  set X := L * E with hX
  have hXu : IsUnit X := hLu.mul hEu
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hXu
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hLu
  have hEdet : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hEu
  have h1 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hXdet
  have h2 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hXdet
  -- E commutes with Zs
  have hEZ : E * Zs = Zs * E := by
    obtain ⟨d, hd⟩ := exp_field_diag (n := n) (ε * h / 2 : ℂ)
    rw [hE, hd, hZs, zProduct, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  have hEE : E * E = mexp ((ε * h : ℂ) • fieldSum n) := by
    rw [hE, mexp, mexp, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; ring
  -- trotterStep = X R X⁻¹
  have hstep : trotterStep B h ε = X * R * X⁻¹ := by
    have : X * R = L * mexp ((ε * h : ℂ) • fieldSum n) * Lᴴ * X := by
      rw [hR, trotterSym, ← hL, ← hE, hX, ← hEE]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_assoc _ X, h2, Matrix.mul_one]
    rfl
  -- conjugatedZ = X Zs X⁻¹
  have hconj : conjugatedZ B ε S = X * Zs * X⁻¹ := by
    rw [conjugatedZ, ← hL, ← hZs, hX, Matrix.mul_inv_rev]
    have hE1 : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hEdet
    calc L * Zs * L⁻¹ = L * Zs * (E * E⁻¹) * L⁻¹ := by rw [hE1, Matrix.mul_one]
      _ = L * (E * Zs) * E⁻¹ * L⁻¹ := by rw [hEZ]; simp only [Matrix.mul_assoc]
      _ = L * E * Zs * (E⁻¹ * L⁻¹) := by simp only [Matrix.mul_assoc]
  have hpow : ∀ j : ℕ, (trotterStep B h ε) ^ j = X * R ^ j * X⁻¹ := fun j => by
    rw [hstep, conj_pow' X R h1 h2]
  refine ⟨?_, ?_⟩
  · show Matrix.trace (conjugatedZ B ε S * (trotterStep B h ε) ^ M) /
        Matrix.trace ((trotterStep B h ε) ^ M) = _
    rw [hpow, hconj, trace_conj X _ h1]
    congr 1
    calc Matrix.trace (X * Zs * X⁻¹ * (X * R ^ M * X⁻¹))
        = Matrix.trace (X * (Zs * (X⁻¹ * X) * R ^ M) * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, trace_conj X _ h1]
  · show Matrix.trace (conjugatedZ B ε S * (trotterStep B h ε) ^ k * conjugatedZ B ε S *
          (trotterStep B h ε) ^ (M - k)) / Matrix.trace ((trotterStep B h ε) ^ M) = _
    rw [hpow, hpow, hpow, hconj, trace_conj X _ h1, trace4 X _ _ _ _ h1]
