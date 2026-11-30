-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.search_box_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:35.228841+00:00
-- url     : https://prove2.me/submissions/e9949173-42b9-49b4-b722-7670ad22d147

import Mathlib

namespace RLT136CS
open Matrix

/-- Cauchy–Schwarz for a positive-definite Gram matrix: `m_s² ≤ (M⁻¹)_ss · mᵀ M m`. -/
theorem coord_sq_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (m : Fin n → ℝ)
    (s : Fin n) : m s ^ 2 ≤ M⁻¹ s s * (m ⬝ᵥ (M *ᵥ m)) := by
  have hdet : IsUnit M.det := (hM.det_pos).ne'.isUnit
  have hT : Mᵀ = M := by
    have := hM.isHermitian.eq
    rw [Matrix.conjTranspose] at this
    ext i j; have := congrFun (congrFun this i) j; simpa using this
  set e : Fin n → ℝ := Pi.single s 1
  set w : Fin n → ℝ := M⁻¹ *ᵥ e
  have hMw : M *ᵥ w = e := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hws : w ⬝ᵥ (M *ᵥ w) = M⁻¹ s s := by
    rw [hMw]; simp [w, e, dotProduct, Pi.single_apply]
  have hwm : w ⬝ᵥ (M *ᵥ m) = m s := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hMw]
    simp [e, dotProduct, Pi.single_apply]
  have hmw : m ⬝ᵥ (M *ᵥ w) = m s := by
    rw [hMw]; simp [e, dotProduct, Pi.single_apply]
  have hpsd : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
    intro x
    have := hM.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hw0 : w ≠ 0 := by
    intro h; have := hMw; rw [h, Matrix.mulVec_zero] at this
    have := congrFun this s; simp [e] at this
  have hwpos : 0 < M⁻¹ s s := by
    rw [← hws]
    have := hM.dotProduct_mulVec_pos hw0
    simpa using this
  -- expand the quadratic form at m - λ w with λ = m_s / w_s
  set lam := m s / M⁻¹ s s
  have hq := hpsd (m - lam • w)
  have hexp : (m - lam • w) ⬝ᵥ (M *ᵥ (m - lam • w)) =
      m ⬝ᵥ (M *ᵥ m) - lam * (m ⬝ᵥ (M *ᵥ w)) - lam * (w ⬝ᵥ (M *ᵥ m)) +
        lam ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hexp, hmw, hwm, hws] at hq
  have : m s ^ 2 / M⁻¹ s s ≤ m ⬝ᵥ (M *ᵥ m) := by
    have e1 : lam * m s = m s ^ 2 / M⁻¹ s s := by simp only [lam]; ring
    have e2 : lam ^ 2 * M⁻¹ s s = m s ^ 2 / M⁻¹ s s := by
      simp only [lam]; field_simp
    nlinarith
  rw [div_le_iff₀ hwpos] at this
  linarith

/-- The constants of (7.4)–(7.5): `(828/17)·2√17 < 402 < 441 = 21²`, while `(828/17)·2√17 > 212`. -/
theorem constants : (828 / 17 : ℝ) * (2 * Real.sqrt 17) < 402 ∧ (402 : ℝ) < 21 ^ 2 ∧
    212 < (828 / 17 : ℝ) * (2 * Real.sqrt 17) := by
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  refine ⟨?_, by norm_num, ?_⟩ <;> nlinarith

/-- Box (7.5): if `m_s² ≤ (828/17)·mᵀMm` and `mᵀMm ≤ 2√17 √p`, then `|m_s| < 21 p^{1/4}`
(for `p > 0`). -/
theorem box (p : ℝ) (hp : 0 < p) (ms Q : ℝ) (h1 : ms ^ 2 ≤ 828 / 17 * Q)
    (h2 : Q ≤ 2 * Real.sqrt 17 * Real.sqrt p) : |ms| < 21 * Real.sqrt (Real.sqrt p) := by
  have hc := constants
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hq : 0 < Real.sqrt (Real.sqrt p) := Real.sqrt_pos.mpr hsp
  have hqq : Real.sqrt (Real.sqrt p) ^ 2 = Real.sqrt p := Real.sq_sqrt hsp.le
  have hlt : ms ^ 2 < (21 * Real.sqrt (Real.sqrt p)) ^ 2 := by
    have : ms ^ 2 ≤ 828 / 17 * (2 * Real.sqrt 17) * Real.sqrt p := by nlinarith
    rw [mul_pow, hqq]; nlinarith
  exact abs_lt_of_sq_lt_sq hlt (by positivity)

end RLT136CS

open Matrix

theorem solution :
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ), M.PosDef → ∀ (m : Fin n → ℝ) (s : Fin n),
      m s ^ 2 ≤ M⁻¹ s s * (m ⬝ᵥ (M *ᵥ m))) ∧
    ((828 / 17 : ℝ) * (2 * Real.sqrt 17) < 402 ∧ (402 : ℝ) < 21 ^ 2 ∧
      212 < (828 / 17 : ℝ) * (2 * Real.sqrt 17)) ∧
    (∀ p ms Q : ℝ, 0 < p → ms ^ 2 ≤ 828 / 17 * Q → Q ≤ 2 * Real.sqrt 17 * Real.sqrt p →
      |ms| < 21 * Real.sqrt (Real.sqrt p)) :=
  ⟨fun M hM m s => RLT136CS.coord_sq_le M hM m s, RLT136CS.constants,
    fun p ms Q hp h1 h2 => RLT136CS.box p hp ms Q h1 h2⟩
