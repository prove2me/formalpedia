-- Prove2me | solution 1 for Auto.aux_lMultiplier_negative_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:33.393484+00:00
-- url     : https://prove2.me/submissions/419fc7a7-4238-45ce-990b-99aca9f20065

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_1f.hex_fd.Thm_Auto_aux_lMultiplierAtScale_sub_eq_convolution_difference
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) :
    lMultiplier γ ι i j =
      lMultiplierAtScale γ ((2 : ℝ) ^ ι.1.1 *
        γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
        lMultiplierAtScale γ ((2 : ℝ) ^ (ι.1.1 + 1) *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j := by
  rw [aux_lMultiplierAtScale_sub_eq_convolution_difference _ _ _
    (mul_pos (zpow_pos (by norm_num) _)
      (aux_spacedSequence_pos (γ.scales_spaced i 1) _))
    (mul_pos (zpow_pos (by norm_num) _)
      (aux_spacedSequence_pos (γ.scales_spaced i 1) _))]
  unfold lMultiplier
  simp [hzero, not_lt_of_ge hnegative.le]
end Auto
