-- Prove2me | solution 2 for Auto.aux_mainTwisted_four_family_aggregation_ofReal_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:54:54.667939+00:00
-- url     : https://prove2.me/submissions/b46fc980-a442-49b2-9f28-0a7c1793ac3e

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b2.hex_80.Thm_Auto_aux_mainTwisted_four_family_aggregation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
namespace Auto
theorem _root_.solution
    {R E0 E1 E2 E3 : ℝ≥0∞} {C0 C1 C2 C3 : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : E0 ≤ ENNReal.ofReal C0 * R)
    (h1 : E1 ≤ ENNReal.ofReal (64 * C1) * R)
    (h2 : E2 ≤ ENNReal.ofReal C2 * R)
    (h3 : E3 ≤ ENNReal.ofReal (64 * C3) * R) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) * R := by
  apply aux_mainTwisted_four_family_aggregation hC0 hC1 hC2 hC3 h0
  · simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), mul_assoc] using h1
  · exact h2
  · simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 64), mul_assoc] using h3
end Auto
