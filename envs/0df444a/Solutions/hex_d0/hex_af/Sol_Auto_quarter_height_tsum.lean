-- Prove2me | solution 1 for Auto.quarter_height_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:54:28.794677+00:00
-- url     : https://prove2.me/submissions/e402c543-e878-40fc-be9b-d41a9a4edd7a

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) :
    (∑' h : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-((h : ℝ) / 4)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ 3 * C) := by
  let q : ℝ := Real.rpow 2 (-(1 / 4 : ℝ))
  let r : ℝ := 7 / 8
  have hrnonneg : 0 ≤ r := by
    dsimp [r]
    norm_num
  have hrlt : ‖r‖ < 1 := by
    dsimp [r]
    norm_num [Real.norm_eq_abs]
  have hqnonneg : 0 ≤ q := by
    dsimp [q]
    exact Real.rpow_nonneg (by norm_num) _
  have hqle : q ≤ r := by
    dsimp [q, r]
    apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num)
    have hpow : (Real.rpow 2 (-(1 / 4 : ℝ))) ^ 4 =
        Real.rpow 2 (-(1 / 4 : ℝ) * 4) := by
      exact (Real.rpow_mul_natCast (x := 2) (by norm_num : (0 : ℝ) ≤ 2)
        (-(1 / 4 : ℝ)) 4).symm
    change (Real.rpow 2 (-(1 / 4 : ℝ))) ^ 4 ≤ (7 / 8 : ℝ) ^ 4
    rw [hpow]
    norm_num [Real.rpow_neg]
  have hqlt : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hqnonneg]
    exact lt_of_le_of_lt hqle (by
      dsimp [r]
      norm_num)
  have hqsum : Summable (fun h : ℕ => q ^ h) :=
    summable_geometric_of_norm_lt_one hqlt
  have hrsum : Summable (fun h : ℕ => r ^ h) :=
    summable_geometric_of_norm_lt_one hrlt
  have hterm (h : ℕ) : q ^ h = Real.rpow 2 (-((h : ℝ) / 4)) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hactual : Summable (fun h : ℕ => C * Real.rpow 2 (-((h : ℝ) / 4))) := by
    simpa only [← hterm] using hqsum.mul_left C
  have hmajor : Summable (fun h : ℕ => C * r ^ h) := hrsum.mul_left C
  have hpoint (h : ℕ) : C * Real.rpow 2 (-((h : ℝ) / 4)) ≤ C * r ^ h := by
    rw [← hterm]
    gcongr
  have hsum : (∑' h : ℕ, C * Real.rpow 2 (-((h : ℝ) / 4))) ≤
      (2 : ℝ) ^ 3 * C := by
    calc
      (∑' h : ℕ, C * Real.rpow 2 (-((h : ℝ) / 4))) ≤ ∑' h : ℕ, C * r ^ h :=
        Summable.tsum_le_tsum hpoint hactual hmajor
      _ = C * (∑' h : ℕ, r ^ h) := by rw [tsum_mul_left]
      _ = C * ((1 - r)⁻¹) := by rw [tsum_geometric_of_norm_lt_one hrlt]
      _ = (2 : ℝ) ^ 3 * C := by
        dsimp [r]
        norm_num
        ring
  have hnonneg (h : ℕ) : 0 ≤ C * Real.rpow 2 (-((h : ℝ) / 4)) :=
    mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  calc
    (∑' h : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-((h : ℝ) / 4)))) =
        ENNReal.ofReal (∑' h : ℕ, C * Real.rpow 2 (-((h : ℝ) / 4))) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg hactual).symm
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ 3 * C) := ENNReal.ofReal_le_ofReal hsum
end Auto
