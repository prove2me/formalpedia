-- Prove2me | solution 1 for Auto.aux_whitney_windowRescale_zero_of_upper_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:16:32.097278+00:00
-- url     : https://prove2.me/submissions/d86c5166-8bab-4ba0-9c63-aa74f687e3ad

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
theorem _root_.solution
    (phi : SchwartzMap ℝ ℝ) (t R : ℝ) (ht : 0 < t)
    (hrescale : ∀ xi : ℝ,
      FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi =
        FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) (t * xi))
    (hsupp : ∀ u : ℝ,
      FourierTransform.fourier (fun x : ℝ => (phi x : ℂ)) u ≠ 0 → |u| ≤ R)
    (xi : ℝ) (hxi : R * t⁻¹ < |xi|) :
    FourierTransform.fourier (fun x : ℝ => (aux_windowRescale phi t x : ℂ)) xi = 0 := by
  rw [hrescale]
  apply Function.notMem_support.mp
  intro hmem
  have hupper := hsupp (t * xi) hmem
  have hlower : R < |t * xi| := by
    calc
      R = t * (R * t⁻¹) := by field_simp [ne_of_gt ht]
      _ < t * |xi| := mul_lt_mul_of_pos_left hxi ht
      _ = |t * xi| := by rw [abs_mul, abs_of_pos ht]
  exact (not_lt_of_ge hupper) hlower
end Auto
