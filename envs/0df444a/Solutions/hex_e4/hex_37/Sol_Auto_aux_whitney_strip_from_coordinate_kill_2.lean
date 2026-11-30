-- Prove2me | solution 2 for Auto.aux_whitney_strip_from_coordinate_kill
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:16:22.116644+00:00
-- url     : https://prove2.me/submissions/df1942a9-6112-40c5-a071-cdecd045758c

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
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hgap : (2 : ℝ) ^ 11 * s ≤ t)
    (hkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| → F z = 0) :
    Function.support F ⊆ {z : EuclideanSpace ℝ (Fin 2) |
      |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * s⁻¹} := by
  intro z hz
  have hneq : F z ≠ 0 := Function.mem_support.mp hz
  have htarget : 128 * t⁻¹ ≤ (2 : ℝ)⁻¹ * s⁻¹ := by
    calc
      128 * t⁻¹ = 128 / t := by rw [div_eq_mul_inv]
      _ ≤ ((2 : ℝ)⁻¹) / s := by
        apply (div_le_div_iff₀ ht hs).2
        norm_num at hgap ⊢
        nlinarith
      _ = (2 : ℝ)⁻¹ * s⁻¹ := by rw [div_eq_mul_inv]
  by_contra hstrip
  have hstrip' : (2 : ℝ)⁻¹ * s⁻¹ < |z 0 + z 1| := lt_of_not_ge hstrip
  have hcoord : 64 * t⁻¹ < |z 0| ∨ 64 * t⁻¹ < |z 1| := by
    by_contra hnone
    push Not at hnone
    have hsum : |z 0 + z 1| ≤ 128 * t⁻¹ := by
      calc
        |z 0 + z 1| ≤ |z 0| + |z 1| := abs_add_le _ _
        _ ≤ 64 * t⁻¹ + 64 * t⁻¹ := add_le_add hnone.1 hnone.2
        _ = 128 * t⁻¹ := by ring
    exact (not_lt_of_ge (hsum.trans htarget)) hstrip'
  rcases hcoord with h0 | h1
  · exact hneq (hkill z 0 h0)
  · exact hneq (hkill z 1 h1)
end Auto
