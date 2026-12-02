-- Prove2me | solution 1 for DeGiorgi.deGiorgi_recurrence_closeout
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:59.752898+00:00
-- url     : https://prove2.me/submissions/8a513510-7733-4e74-838b-8a419dc34452

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {Y : ℕ → ℝ} {C_rec B α : ℝ}
    (hC : 0 < C_rec) (hB : 1 < B) (hα : 0 < α)
    (hY_nonneg : ∀ n, 0 ≤ Y n)
    (h_rec : ∀ n, Y (n + 1) ≤ C_rec * B ^ n * Y n ^ (1 + α))
    (h_small : Y 0 ≤ C_rec ^ (-(1 : ℝ) / α) * B ^ (-(1 : ℝ) / α ^ 2)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, Y n < ε := by
  let X : ℝ := C_rec * B ^ ((1 : ℝ) / α)
  let D : ℝ := X ^ ((1 : ℝ) / α)
  let q : ℝ := B ^ (-(1 : ℝ) / α)
  let W : ℕ → ℝ := fun n => B ^ ((n : ℝ) / α) * Y n
  let Z : ℕ → ℝ := fun n => D * W n
  have hBpos : 0 < B := by linarith
  have hX_nonneg : 0 ≤ X := by
    dsimp [X]
    positivity
  have hD_pos : 0 < D := by
    dsimp [D]
    positivity
  have hD_nonneg : 0 ≤ D := hD_pos.le
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    have hneg : -(1 : ℝ) / α < 0 := by
      have hαinv_pos : 0 < (1 : ℝ) / α := by positivity
      rw [show -(1 : ℝ) / α = -((1 : ℝ) / α) by ring]
      simpa using neg_neg_of_pos hαinv_pos
    exact Real.rpow_lt_one_of_one_lt_of_neg hB hneg
  have hW_nonneg : ∀ n, 0 ≤ W n := by
    intro n
    dsimp [W]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hBpos) _) (hY_nonneg n)
  have hDα : D ^ α = X := by
    dsimp [D]
    simpa [one_div] using (Real.rpow_inv_rpow hX_nonneg hα.ne')
  have h_small' : Y 0 ≤ D⁻¹ := by
    have hBterm : (B ^ ((1 : ℝ) / α)) ^ (-(1 : ℝ) / α) = B ^ (-(1 : ℝ) / α ^ 2) := by
      rw [← Real.rpow_mul (le_of_lt hBpos)]
      congr 1
      ring
    have hrewrite : C_rec ^ (-(1 : ℝ) / α) * B ^ (-(1 : ℝ) / α ^ 2) = D⁻¹ := by
      dsimp [D, X]
      rw [← Real.rpow_neg hX_nonneg]
      rw [Real.mul_rpow hC.le (by positivity)]
      rw [← hBterm]
      rw [show (-1 : ℝ) / α = -(1 / α) by ring]
    simpa [hrewrite] using h_small
  have hW_rec : ∀ n, W (n + 1) ≤ X * W n ^ (1 + α) := by
    intro n
    have hBn : (B ^ n : ℝ) = B ^ (n : ℝ) := by
      exact (Real.rpow_natCast B n).symm
    calc
      W (n + 1) = B ^ (((n + 1 : ℕ) : ℝ) / α) * Y (n + 1) := by
        simp [W]
      _ ≤ B ^ (((n + 1 : ℕ) : ℝ) / α) * (C_rec * B ^ n * Y n ^ (1 + α)) := by
        gcongr
        exact h_rec n
      _ = X * W n ^ (1 + α) := by
        dsimp [X, W]
        rw [hBn]
        rw [Real.mul_rpow (by positivity) (hY_nonneg n)]
        have hBpow : (B ^ ((n : ℝ) / α)) ^ (1 + α) = B ^ (((n : ℝ) / α) * (1 + α)) := by
          rw [← Real.rpow_mul (le_of_lt hBpos)]
        rw [hBpow]
        have hBcombine :
            B ^ (((n + 1 : ℕ) : ℝ) / α) * B ^ (n : ℝ) =
              B ^ ((1 : ℝ) / α) * B ^ (((n : ℝ) / α) * (1 + α)) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
          congr 1
          rw [show (((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1) by norm_num]
          field_simp [hα.ne']
          ring
        calc
          B ^ (((n + 1 : ℕ) : ℝ) / α) * (C_rec * B ^ (n : ℝ) * Y n ^ (1 + α))
              = C_rec * (B ^ (((n + 1 : ℕ) : ℝ) / α) * B ^ (n : ℝ)) * Y n ^ (1 + α) := by ring
          _ = C_rec * (B ^ ((1 : ℝ) / α) * B ^ (((n : ℝ) / α) * (1 + α))) * Y n ^ (1 + α) := by
            rw [hBcombine]
          _ = C_rec * B ^ ((1 : ℝ) / α) * (B ^ (((n : ℝ) / α) * (1 + α)) * Y n ^ (1 + α)) := by
            ring
  have hZ_rec : ∀ n, Z (n + 1) ≤ Z n ^ (1 + α) := by
    intro n
    calc
      Z (n + 1) = D * W (n + 1) := by
        simp [Z]
      _ ≤ D * (X * W n ^ (1 + α)) := by
        gcongr
        exact hW_rec n
      _ = D * X * W n ^ (1 + α) := by ring
      _ = D * D ^ α * W n ^ (1 + α) := by rw [hDα]
      _ = D ^ (1 + α) * W n ^ (1 + α) := by
        have hmul : D * D ^ α = D ^ (1 + α) := by
          calc
            D * D ^ α = D ^ (1 : ℝ) * D ^ α := by rw [Real.rpow_one]
            _ = D ^ (1 + α) := by rw [← Real.rpow_add hD_pos]
        rw [hmul]
      _ = (D * W n) ^ (1 + α) := by
        rw [← Real.mul_rpow hD_nonneg (hW_nonneg n)]
      _ = Z n ^ (1 + α) := by
        simp [Z]
  have hZ_nonneg : ∀ n, 0 ≤ Z n := by
    intro n
    dsimp [Z]
    exact mul_nonneg hD_nonneg (hW_nonneg n)
  have hZ_le_one : ∀ n, Z n ≤ 1 := by
    intro n
    induction n with
    | zero =>
        calc
          Z 0 = D * Y 0 := by
            simp [Z, W]
          _ ≤ D * D⁻¹ := by
            gcongr
          _ = 1 := by
            field_simp [hD_pos.ne']
    | succ n ihn =>
        have hpow : Z n ^ (1 + α) ≤ 1 := by
          exact Real.rpow_le_one (hZ_nonneg n) ihn (by positivity)
        exact (hZ_rec n).trans hpow
  have hY_bound : ∀ n, Y n ≤ D⁻¹ * q ^ n := by
    intro n
    have hW_bound : W n ≤ D⁻¹ := by
      rw [inv_eq_one_div]
      refine (le_div_iff₀ hD_pos).2 ?_
      simpa [Z, mul_assoc, mul_comm, mul_left_comm] using hZ_le_one n
    have hY_eq : Y n = B ^ (-(n : ℝ) / α) * W n := by
      dsimp [W]
      have hcancel : B ^ (-(n : ℝ) / α) * B ^ ((n : ℝ) / α) = 1 := by
        rw [← Real.rpow_add hBpos]
        rw [show -(n : ℝ) / α + (n : ℝ) / α = 0 by ring, Real.rpow_zero]
      calc
        Y n = 1 * Y n := by ring
        _ = (B ^ (-(n : ℝ) / α) * B ^ ((n : ℝ) / α)) * Y n := by rw [hcancel]
        _ = B ^ (-(n : ℝ) / α) * W n := by ring
    calc
      Y n = B ^ (-(n : ℝ) / α) * W n := hY_eq
      _ ≤ B ^ (-(n : ℝ) / α) * D⁻¹ := by
        gcongr
      _ = D⁻¹ * B ^ (-(n : ℝ) / α) := by ring
      _ = D⁻¹ * q ^ n := by
        congr 1
        dsimp [q]
        rw [show -(n : ℝ) / α = (-(1 : ℝ) / α) * n by ring]
        rw [Real.rpow_mul (le_of_lt hBpos), Real.rpow_natCast]
  have hgeom :
      Filter.Tendsto (fun n : ℕ => D⁻¹ * q ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul D⁻¹
  intro ε hε
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨N, hN⟩ := hgeom ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hgeom_lt : D⁻¹ * q ^ n < ε := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact lt_of_le_of_lt (hY_bound n) hgeom_lt
end DeGiorgi
