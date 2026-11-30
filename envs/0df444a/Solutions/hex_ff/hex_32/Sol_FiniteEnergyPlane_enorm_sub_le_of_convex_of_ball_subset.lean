-- Prove2me | solution 1 for FiniteEnergyPlane.enorm_sub_le_of_convex_of_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T17:39:34.270085+00:00
-- url     : https://prove2.me/submissions/6d10e5a3-4849-473e-b169-4fe600029742

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.Analysis.SpecificLimits.Basic



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

theorem enorm_sub_le_of_convex_of_ball_subset_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) (ρ R : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    ∃ K : ℝ, ∀ (U : Set ℂ) (z₀ : ℂ), Convex ℝ U → ball z₀ ρ ⊆ U → U ⊆ ball z₀ R →
      ∀ g : ℂ → E, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
        ‖g z - g z₀‖ₑ ≤ ENNReal.ofReal K *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) := by
  obtain ⟨C, hC⟩ := JHolomorphic.enorm_sub_le_of_contDiffOn_ball (E := E) p hp
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  set α : ℝ := 1 - 2 / p with hα
  have hα0 : 0 < α := by
    rw [hα]; have : 2 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  set θ : ℝ := 1 - ρ / (2 * R) with hθ
  have hρ2R : ρ / (2 * R) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hρ2R0 : 0 < ρ / (2 * R) := div_pos hρ (by linarith)
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  set q : ℝ := θ ^ α with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hθ0.le α
  have hq1 : q < 1 := Real.rpow_lt_one hθ0.le hθ1 hα0
  set K : ℝ := (max C 0 + 1) * ρ ^ α / (1 - q) with hK
  have hK0 : 0 < K := by
    rw [hK]
    apply div_pos _ (by linarith)
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hρ α)
  refine ⟨K, ?_⟩
  intro U z₀ hU hB hUR g hg z hz
  set EU := eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) with hEU
  by_cases hEt : EU = ⊤
  · rw [hEt, ENNReal.mul_top (by simpa using hK0)]; exact le_top
  set L : ℝ := EU.toReal with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hEL : EU = ENNReal.ofReal L := (ENNReal.ofReal_toReal hEt).symm
  -- the chain of centres
  set w : ℕ → ℂ := fun k => z + (θ ^ k) • (z₀ - z) with hw
  have hzz : ‖z₀ - z‖ < R := by
    have := hUR hz; rw [mem_ball, dist_eq_norm] at this; rwa [norm_sub_rev]
  have hball : ∀ k : ℕ, ball (w k) (ρ * θ ^ k) ⊆ U := by
    intro k y hy
    set t : ℝ := θ ^ k with ht
    have ht0 : 0 < t := pow_pos hθ0 k
    have ht1 : t ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    set y' : ℂ := z₀ + t⁻¹ • (y - w k) with hy'
    have hy'B : y' ∈ ball z₀ ρ := by
      rw [mem_ball, dist_eq_norm, hy', add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 ht0)]
      rw [mem_ball, dist_eq_norm] at hy
      rw [inv_mul_lt_iff₀ ht0]; linarith
    have hyeq : y = (1 - t) • z + t • y' := by
      rw [hy', smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      simp only [hw]
      rw [← ht]
      module
    rw [hyeq]
    exact hU hz (hB hy'B) (by linarith) ht0.le (by ring)
  have hwU : ∀ k : ℕ, w k ∈ U := fun k =>
    hball k (mem_ball_self (mul_pos hρ (pow_pos hθ0 k)))
  have hw0 : w 0 = z₀ := by simp [hw]
  -- one step of the chain
  set A : ℝ := max C 0 * ρ ^ α * L with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (le_max_right _ _)
    (Real.rpow_nonneg hρ.le α)) hL0
  have hstep : ∀ k : ℕ, ‖g (w (k + 1)) - g (w k)‖ ≤ A * q ^ k := by
    intro k
    have hr0 : 0 < ρ * θ ^ k := mul_pos hρ (pow_pos hθ0 k)
    have hmem : w (k + 1) ∈ ball (w k) (ρ * θ ^ k) := by
      rw [mem_ball, dist_eq_norm]
      have : w (k + 1) - w k = (θ ^ k * (θ - 1)) • (z₀ - z) := by
        simp only [hw]; rw [pow_succ]; module
      rw [this, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hθ0 k),
        abs_of_neg (by linarith), show -(θ - 1) = ρ / (2 * R) by rw [hθ]; ring]
      have h1 : ρ / (2 * R) * ‖z₀ - z‖ < ρ := by
        calc ρ / (2 * R) * ‖z₀ - z‖ ≤ ρ / (2 * R) * R :=
              mul_le_mul_of_nonneg_left hzz.le hρ2R0.le
          _ = ρ / 2 := by field_simp
          _ < ρ := by linarith
      calc θ ^ k * (ρ / (2 * R)) * ‖z₀ - z‖ = θ ^ k * (ρ / (2 * R) * ‖z₀ - z‖) := by ring
        _ < θ ^ k * ρ := mul_lt_mul_of_pos_left h1 (pow_pos hθ0 k)
        _ = ρ * θ ^ k := by ring
    have h := hC (w k) (ρ * θ ^ k) hr0 g (hg.mono (hball k)) (w (k + 1)) hmem (w k)
      (mem_ball_self hr0)
    have hmono : eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict (ball (w k) (ρ * θ ^ k)))
        ≤ EU := eLpNorm_mono_measure _ (Measure.restrict_mono (hball k) le_rfl)
    have hpow : (ρ * θ ^ k) ^ α = ρ ^ α * q ^ k := by
      rw [Real.mul_rpow hρ.le (pow_nonneg hθ0.le k), hq, Real.rpow_pow_comm hθ0.le]
    have h2 : ‖g (w (k + 1)) - g (w k)‖ₑ ≤ ENNReal.ofReal (A * q ^ k) := by
      calc ‖g (w (k + 1)) - g (w k)‖ₑ
          ≤ ENNReal.ofReal (C * (ρ * θ ^ k) ^ α) *
              eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
                (volume.restrict (ball (w k) (ρ * θ ^ k))) := h
        _ ≤ ENNReal.ofReal (max C 0 * (ρ * θ ^ k) ^ α) * EU := by
              gcongr
              · exact le_max_left _ _
        _ = ENNReal.ofReal (A * q ^ k) := by
              rw [hEL, ← ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _)
                (Real.rpow_nonneg (mul_pos hρ (pow_pos hθ0 k)).le α)), hpow, hA]
              congr 1; ring
    rw [← ofReal_norm_eq_enorm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA0 (pow_nonneg hq0 k))).1 h2
  -- telescoping
  have hsum : ∀ N : ℕ, ‖g (w N) - g z₀‖ ≤ A * ∑ k ∈ Finset.range N, q ^ k := by
    intro N
    induction N with
    | zero => simp [hw0]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      calc ‖g (w (n + 1)) - g z₀‖ = ‖(g (w (n + 1)) - g (w n)) + (g (w n) - g z₀)‖ := by
            congr 1; abel
        _ ≤ ‖g (w (n + 1)) - g (w n)‖ + ‖g (w n) - g z₀‖ := norm_add_le _ _
        _ ≤ A * q ^ n + A * ∑ k ∈ Finset.range n, q ^ k := add_le_add (hstep n) ih
        _ = _ := by ring
  have hgeom : ∀ N : ℕ, ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
    intro N
    rw [geom_sum_eq hq1.ne, ← neg_sub 1 (q ^ N), ← neg_sub 1 q, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (by linarith)
  have hbound : ∀ N : ℕ, ‖g (w N) - g z₀‖ ≤ K * L := by
    intro N
    calc ‖g (w N) - g z₀‖ ≤ A * (1 / (1 - q)) :=
          (hsum N).trans (mul_le_mul_of_nonneg_left (hgeom N) hA0)
      _ ≤ K * L := by
          rw [hA, hK]
          have h1q : 0 < 1 - q := by linarith
          rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1q]
          have : max C 0 * ρ ^ α ≤ (max C 0 + 1) * ρ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ.le α)
          exact mul_le_mul_of_nonneg_right this hL0
  -- the limit
  have hwt : Tendsto w atTop (𝓝 z) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).smul_const
      (z₀ - z)).const_add z
    simpa [hw] using h
  have hwt' : Tendsto w atTop (𝓝[U] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hwt, Eventually.of_forall hwU⟩
  have hgt : Tendsto (fun N => ‖g (w N) - g z₀‖) atTop (𝓝 ‖g z - g z₀‖) :=
    (((hg.continuousOn z hz).tendsto.comp hwt').sub_const _).norm
  have hfin : ‖g z - g z₀‖ ≤ K * L := le_of_tendsto' hgt hbound
  rw [hEL, ← ENNReal.ofReal_mul hK0.le, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hfin

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) (ρ R : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    ∃ K : ℝ, ∀ (U : Set ℂ) (z₀ : ℂ), Convex ℝ U → ball z₀ ρ ⊆ U → U ⊆ ball z₀ R →
      ∀ g : ℂ → E, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
        ‖g z - g z₀‖ₑ ≤ ENNReal.ofReal K *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) :=
  FiniteEnergyPlane.enorm_sub_le_of_convex_of_ball_subset_aux p hp ρ R hρ hρR
