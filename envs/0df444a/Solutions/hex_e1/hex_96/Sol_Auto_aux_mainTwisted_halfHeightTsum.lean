-- Prove2me | solution 1 for Auto.aux_mainTwisted_halfHeightTsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:10.484659+00:00
-- url     : https://prove2.me/submissions/90cbca4c-42e5-4ea6-b4ad-93f61bdde268

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution (C : ℝ) (hC : 0 ≤ C) :
    (∑' h : ℕ, ENNReal.ofReal (C * (1 / 2 : ℝ) ^ h)) ≤
      ENNReal.ofReal (2 * C) := by
  let r : ℝ := 1 / 2
  have hrlt : ‖r‖ < 1 := by
    dsimp [r]
    norm_num [Real.norm_eq_abs]
  have hrsum : Summable (fun h : ℕ => r ^ h) :=
    summable_geometric_of_norm_lt_one hrlt
  have hactual : Summable (fun h : ℕ => C * (1 / 2 : ℝ) ^ h) := by
    simpa only [r] using hrsum.mul_left C
  have hsum : (∑' h : ℕ, C * (1 / 2 : ℝ) ^ h) ≤ 2 * C := by
    calc
      (∑' h : ℕ, C * (1 / 2 : ℝ) ^ h) = C * (∑' h : ℕ, r ^ h) := by
        rw [tsum_mul_left]
      _ = C * ((1 - r)⁻¹) := by rw [tsum_geometric_of_norm_lt_one hrlt]
      _ = 2 * C := by dsimp [r]; norm_num; ring
      _ ≤ 2 * C := le_rfl
  have hnonneg (h : ℕ) : 0 ≤ C * (1 / 2 : ℝ) ^ h :=
    mul_nonneg hC (pow_nonneg (by norm_num) _)
  calc
    (∑' h : ℕ, ENNReal.ofReal (C * (1 / 2 : ℝ) ^ h)) =
        ENNReal.ofReal (∑' h : ℕ, C * (1 / 2 : ℝ) ^ h) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg hactual).symm
    _ ≤ ENNReal.ofReal (2 * C) := ENNReal.ofReal_le_ofReal hsum
end Auto
