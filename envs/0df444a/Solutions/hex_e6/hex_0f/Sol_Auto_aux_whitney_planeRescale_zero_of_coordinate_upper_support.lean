-- Prove2me | solution 1 for Auto.aux_whitney_planeRescale_zero_of_coordinate_upper_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:16:50.481478+00:00
-- url     : https://prove2.me/submissions/a4cc4b3b-f606-4fa7-8d37-47d56da10c05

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
    (K : RealPlane → ℝ) (t R : ℝ) (ht : 0 < t)
    (hrescale : ∀ z : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier (aux_planeRescale t K) z = aux_planeFourier K (t • z))
    (hsupp : ∀ u : EuclideanSpace ℝ (Fin 2),
      aux_planeFourier K u ≠ 0 → ∀ q : Fin 2, |u q| ≤ R)
    (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2) (hxi : R * t⁻¹ < |z q|) :
    aux_planeFourier (aux_planeRescale t K) z = 0 := by
  rw [hrescale]
  apply Function.notMem_support.mp
  intro hmem
  have hupper := hsupp (t • z) hmem q
  have hcoord : (t • z) q = t * z q := by rfl
  rw [hcoord] at hupper
  have hlower : R < |t * z q| := by
    calc
      R = t * (R * t⁻¹) := by field_simp [ne_of_gt ht]
      _ < t * |z q| := mul_lt_mul_of_pos_left hxi ht
      _ = |t * z q| := by rw [abs_mul, abs_of_pos ht]
  exact (not_lt_of_ge hupper) hlower
end Auto
