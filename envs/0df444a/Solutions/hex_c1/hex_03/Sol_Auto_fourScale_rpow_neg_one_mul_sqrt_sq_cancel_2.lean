-- Prove2me | solution 2 for Auto.fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:30.019038+00:00
-- url     : https://prove2.me/submissions/953aa68d-a6fd-4605-b54a-39cf9abc3f57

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
theorem _root_.solution (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c := by
  by_cases hgzero : g = 0
  · rw [hzero hgzero]
    simp
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hgzero)
    have hsq : Real.sqrt g * Real.sqrt g = g := by
      calc
        Real.sqrt g * Real.sqrt g = Real.sqrt g ^ 2 := by ring
        _ = g := Real.sq_sqrt hg
    have hscalar : g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g = 1 := by
      calc
        g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g =
            g ^ (-1 : ℝ) * (Real.sqrt g * Real.sqrt g) := by ring
        _ = g⁻¹ * g := by rw [Real.rpow_neg_one, hsq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hgpos)
    have hscalarC : ((g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g : ℝ) : ℂ) = 1 := by
      exact_mod_cast hscalar
    calc
      (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) =
          c * ((g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g : ℝ) : ℂ) := by
            push_cast
            ring
      _ = c := by rw [hscalarC, mul_one]
end Auto
