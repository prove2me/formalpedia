-- Prove2me | solution 1 for DirichletTransform.TwoVariable.summable_norm_quadraticSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:39.243166+00:00
-- url     : https://prove2.me/submissions/663daed1-f6f8-4d34-b789-146c0e90d36b

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Theorems.hex_ea.hex_04.Thm_DirichletTransform_TwoVariable_norm_quadraticSeriesCoeff_le

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a c w : ℂ) (hc : 1 / 2 ≤ c.re)
    (hw : 4 * (‖a‖ + 1) * ‖w‖ < 1 / 2) :
    Summable fun mk : ℕ × ℕ =>
      ‖quadraticSeriesCoeff a c mk.1 mk.2 * w ^ (2 * (mk.1 + mk.2))‖ := by
  let B := 4 * (‖a‖ + 1)
  have hB : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg a]
  have hB0 : 0 ≤ B := le_trans zero_le_one hB
  have hsmall : B ^ 2 * ‖w‖ ^ 2 < 1 := by
    have h := pow_lt_one₀ (mul_nonneg hB0 (norm_nonneg w))
      (lt_trans hw (by norm_num : (1 / 2 : ℝ) < 1)) (by decide : 2 ≠ 0)
    simpa only [mul_pow] using h
  have hsmall' : B * ‖w‖ ^ 2 < 1 := by
    have hle : B * ‖w‖ ^ 2 ≤ B ^ 2 * ‖w‖ ^ 2 := by gcongr; nlinarith
    exact hle.trans_lt hsmall
  have hsum := (summable_geometric_of_lt_one (by positivity) hsmall).mul_of_nonneg
    (summable_geometric_of_lt_one (by positivity) hsmall')
    (fun _ => by positivity) (fun _ => by positivity)
  apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨m, k⟩
  rw [norm_mul, norm_pow]
  calc
    _ ≤ B ^ (2 * m + k) * ‖w‖ ^ (2 * (m + k)) := by
      gcongr
      exact norm_quadraticSeriesCoeff_le a c hc m k
    _ = (B ^ 2 * ‖w‖ ^ 2) ^ m * (B * ‖w‖ ^ 2) ^ k := by
      simp only [pow_add, pow_mul, mul_pow]
      ring
end DirichletTransform.TwoVariable
