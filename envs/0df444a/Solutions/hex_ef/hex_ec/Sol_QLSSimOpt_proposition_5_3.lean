-- Prove2me | solution 1 for QLSSimOpt.proposition_5_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:35:57.044395+00:00
-- url     : https://prove2.me/submissions/927acf34-96e4-4f46-8253-ff77636014d9

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic


open QAlgorithms Matrix
open scoped ComplexConjugate ComplexOrder

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ) (A : Matrix ι ι ℂ)
    (hκ : 1 ≤ κ) (hA : A.IsHermitian)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc (-1) (-κ⁻¹) ∪ Set.Icc κ⁻¹ 1) :
    IsUnit A ∧
    ((1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) - 1).PosSemidef ∧
    ((2 : Matrix ι ι ℂ) - (1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹))).PosSemidef ∧
    (1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) * A *
        (A * A + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = A⁻¹ := by
  set c : ℝ := (κ ^ 2)⁻¹ with hc
  have hκ0 : 0 < κ := by linarith
  have hc0 : 0 < c := by positivity
  set ev := hA.eigenvalues with hev
  -- spectral facts: ev i ≠ 0 and c * (ev i)⁻¹ ^ 2 ≤ 1
  have hsq : ∀ i, κ⁻¹ ^ 2 ≤ ev i ^ 2 := by
    intro i
    have hk : 0 ≤ κ⁻¹ := by positivity
    rcases hspec i with h | h
    · nlinarith [h.1, h.2]
    · nlinarith [h.1, h.2]
  have hne : ∀ i, ev i ≠ 0 := by
    intro i h
    have := hsq i
    rw [h] at this
    have : 0 < κ⁻¹ ^ 2 := by positivity
    linarith
  have hle : ∀ i, c * (ev i)⁻¹ ^ 2 ≤ 1 := by
    intro i
    have hp : 0 < ev i ^ 2 := by have := hne i; positivity
    rw [hc, inv_pow, ← mul_inv, inv_le_one₀ (by positivity)]
    have := hsq i
    rw [inv_pow] at this
    have h2 : (κ ^ 2)⁻¹ * (κ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hAeq : A = U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  set B : Matrix ι ι ℂ := U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * star U with hB
  have hAB : A * B = 1 := by
    rw [hAeq, hB]
    calc U * diagonal (fun i => ((ev i : ℝ) : ℂ)) * star U *
          (U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * star U)
        = U * (diagonal (fun i => ((ev i : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU1, Matrix.mul_one, diagonal_mul_diagonal]
          have : (fun i => ((ev i : ℝ) : ℂ) * (((ev i)⁻¹ : ℝ) : ℂ)) = fun _ => 1 := by
            funext i
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hne i), Complex.ofReal_one]
          rw [this, diagonal_one, Matrix.mul_one, hU2]
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv hAB
  have hdet : IsUnit A.det := by
    rw [hA.det_eq_prod_eigenvalues]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa using hne i).isUnit
  have hUnit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  have hBB : B * B = U * diagonal (fun i => ((((ev i)⁻¹ ^ 2 : ℝ)) : ℂ)) * star U := by
    rw [hB]
    calc U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * star U *
          (U * diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * star U)
        = U * (diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => (((ev i)⁻¹ : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hU1, Matrix.mul_one, diagonal_mul_diagonal]
          congr 3
          funext i
          push_cast; ring
  have hUH : star U = Uᴴ := rfl
  refine ⟨hUnit, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, hinv, hBB, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rw [hUH]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (by have := hne i; positivity)
  · have h2 : (2 : Matrix ι ι ℂ) - (1 + ((c : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) =
        U * diagonal (fun i => ((1 - c * (ev i)⁻¹ ^ 2 : ℝ) : ℂ)) * star U := by
      rw [hinv, hBB]
      have e : diagonal (fun i => ((1 - c * (ev i)⁻¹ ^ 2 : ℝ) : ℂ)) =
          1 - ((c : ℝ) : ℂ) • diagonal (fun i => ((((ev i)⁻¹ ^ 2 : ℝ)) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc U, ← Matrix.mul_assoc]
      rw [show (2 : Matrix ι ι ℂ) = 1 + 1 by norm_num]
      simp only [Matrix.mul_assoc]
      abel
    rw [h2, hUH]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ U
    rw [posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (by linarith [hle i])
  · have hM : (A * A + ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
      have h1 : (A * A).PosSemidef := by
        have := posSemidef_conjTranspose_mul_self A
        rwa [hA.eq] at this
      refine PosDef.posSemidef_add h1 ?_
      exact PosDef.one.smul (by exact_mod_cast hc0)
    have hMu : IsUnit (A * A + ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
    have hAi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
    have hk : (1 + ((c : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) * A =
        A⁻¹ * (A * A + ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc, hAi,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hAi, Matrix.mul_smul, Matrix.mul_one]
    rw [hk, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]
