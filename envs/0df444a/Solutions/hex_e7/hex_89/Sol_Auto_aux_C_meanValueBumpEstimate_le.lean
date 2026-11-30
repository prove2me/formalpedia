-- Prove2me | solution 1 for Auto.aux_C_meanValueBumpEstimate_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:19.99105+00:00
-- url     : https://prove2.me/submissions/21711c6b-b7a2-479a-b185-10c7fe554fbe

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_meanValueBumpEstimate N ≤ (2 : ℝ) ^ (2 * N + 1) := by
  let q : ℝ := (2 * Real.pi)⁻¹
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqle : q ≤ 1 := by
    dsimp [q]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by nlinarith [Real.pi_gt_three] : 0 < 2 * Real.pi)).2
    nlinarith [Real.pi_gt_three]
  have hpow : (1 + q) ^ N ≤ (2 : ℝ) ^ N := by
    apply pow_le_pow_left₀
    · linarith
    · linarith
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow' : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hmax : max 2 ((1 + q) ^ N) ≤ (2 : ℝ) ^ (N + 1) :=
    max_le htwo (hpow.trans hpow')
  rw [C_meanValueBumpEstimate]
  change (2 : ℝ) ^ N * max 2 ((1 + q) ^ N) ≤ (2 : ℝ) ^ (2 * N + 1)
  calc
    (2 : ℝ) ^ N * max 2 ((1 + q) ^ N) ≤
        (2 : ℝ) ^ N * (2 : ℝ) ^ (N + 1) :=
      mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (2 : ℝ) ^ (2 * N + 1) := by
      rw [← pow_add]
      congr 1
      omega
end Auto
