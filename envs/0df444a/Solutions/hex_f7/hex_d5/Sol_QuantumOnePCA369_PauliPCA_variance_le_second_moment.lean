-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.variance_le_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:12:13.344579+00:00
-- url     : https://prove2.me/submissions/3a965b7a-e04e-43f4-9093-357abeae3f3b

import Mathlib
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix
namespace QuantumOnePCA369.PauliPCA.MUaux
theorem mu_choice (M L b2 bi2 : ℝ) (hM : 0 < M) (hL : 0 < L) (_hb : 0 ≤ b2) (hbi : b2 ≤ bi2)
    (hbi0 : 0 < bi2) :
    4 * Real.sqrt (M * bi2 / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M)
        + b2 / Real.sqrt (M * bi2 / L) ≤ 4 * Real.sqrt (bi2 * L / M) := by
  set μ := Real.sqrt (M * bi2 / L) with hμ
  set s := Real.sqrt (bi2 * L / M) with hs
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hμsq : μ ^ 2 = M * bi2 / L := Real.sq_sqrt (by positivity)
  have hssq : s ^ 2 = bi2 * L / M := Real.sq_sqrt (by positivity)
  have h1 : μ * L / M = s := by
    have hnn : 0 ≤ μ * L / M := by positivity
    have : (μ * L / M) ^ 2 = s ^ 2 := by
      rw [hssq, div_pow, mul_pow, hμsq]
      field_simp
    exact (pow_left_inj₀ hnn hs0 two_ne_zero).1 this
  have h2 : μ * s = bi2 := by
    have hnn : 0 ≤ μ * s := by positivity
    have : (μ * s) ^ 2 = bi2 ^ 2 := by
      rw [mul_pow, hμsq, hssq]; field_simp
    exact (pow_left_inj₀ hnn hbi0.le two_ne_zero).1 this
  have hbias : b2 / μ ≤ s := by
    rw [div_le_iff₀ hμ0]; nlinarith
  have hvar : Real.sqrt (2 * b2 * L / M) ≤ 3 / 2 * s := by
    rw [Real.sqrt_le_left (by positivity)]
    have : 2 * b2 * L / M ≤ 2 * (bi2 * L / M) := by
      rw [show 2 * b2 * L / M = 2 * (b2 * L / M) by ring]
      gcongr
    nlinarith [hssq]
  have hfirst : 4 * μ * L / (3 * M) = 4 / 3 * s := by
    rw [← h1]; field_simp
  rw [hfirst]
  nlinarith
theorem var_le_second_moment {d : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (_hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Y : Ω → Matrix (Fin d) (Fin d) ℂ) (hY : ∀ ω, (Y ω).IsHermitian) :
    ∑ ω, p ω • ((Y ω - ∑ ω', p ω' • Y ω') * (Y ω - ∑ ω', p ω' • Y ω'))
      ≤ ∑ ω, p ω • (Y ω * Y ω) := by
  set m := ∑ ω', p ω' • Y ω' with hm
  have hmH : m.IsHermitian := by
    have : IsSelfAdjoint m := isSelfAdjoint_sum _ fun ω _ =>
      IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hY ω).isSelfAdjoint
    exact this
  have key : ∑ ω, p ω • ((Y ω - m) * (Y ω - m)) = ∑ ω, p ω • (Y ω * Y ω) - m * m := by
    have e : ∀ ω, p ω • ((Y ω - m) * (Y ω - m)) =
        p ω • (Y ω * Y ω) - (p ω • Y ω) * m - m * (p ω • Y ω) + p ω • (m * m) := by
      intro ω
      simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_smul, hp1, one_smul, ← hm]
    abel
  rw [key, sub_le_self_iff]
  have : m * m = star m * m := by rw [show star m = m from hmH]
  rw [this]; exact star_mul_self_nonneg _
end QuantumOnePCA369.PauliPCA.MUaux
theorem solution :
    ∀ {d : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → ∀ (Y : Ω → Matrix (Fin d) (Fin d) ℂ), (∀ ω, (Y ω).IsHermitian) → ∑ ω, p ω • ((Y ω - ∑ ω', p ω' • Y ω') * (Y ω - ∑ ω', p ω' • Y ω')) ≤ ∑ ω, p ω • (Y ω * Y ω) := by
  intro d Ω _ p hp hp1 Y hY
  exact QuantumOnePCA369.PauliPCA.MUaux.var_le_second_moment p hp hp1 Y hY
