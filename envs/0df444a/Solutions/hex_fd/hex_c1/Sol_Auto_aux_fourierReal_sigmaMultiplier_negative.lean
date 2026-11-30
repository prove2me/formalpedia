-- Prove2me | solution 1 for Auto.aux_fourierReal_sigmaMultiplier_negative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:14.343939+00:00
-- url     : https://prove2.me/submissions/d04ce3a4-8dcd-4f18-bdf8-621e5da04a10

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_53.hex_1b.Thm_Auto_aux_squareRootGaussianDifference_fourier
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0) (u : ℝ) :
    aux_fourierReal (sigmaMultiplier γ ι i j) u =
      (Real.sqrt (Auto.gaussian
        ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1) * u) -
        Auto.gaussian
          ((2 : ℝ) ^ ι.1.1 * γ.scales i 1 (j - (geometricDelta γ : ℤ)) * u)) : ℂ) := by
  have hnotpositive : ¬ 0 < ι.1.1 := not_lt_of_ge hnegative.le
  rw [sigmaMultiplier, dif_neg hzero, dif_neg hnotpositive]
  let a : ℤ → ℝ := fun r => (2 : ℝ) ^ ι.1.1 *
    γ.scales i 1 (r - (geometricDelta γ : ℤ))
  have ha : SpacedSequence a := by
    dsimp [a]
    exact smul_mem_A (shift_mem_A (γ.scales_spaced i 1) (-(geometricDelta γ : ℤ)))
      (zpow_pos (by norm_num) ι.1.1)
  convert aux_squareRootGaussianDifference_fourier ha j u using 1;
    dsimp [a]; ring_nf
end Auto
