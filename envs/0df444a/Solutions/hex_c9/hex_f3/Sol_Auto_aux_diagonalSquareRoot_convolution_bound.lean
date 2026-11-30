-- Prove2me | solution 1 for Auto.aux_diagonalSquareRoot_convolution_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:21.357841+00:00
-- url     : https://prove2.me/submissions/917c1b9f-9a5d-4d69-8a44-a643bc9df3e7

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_8c.hex_10.Thm_Auto_twoBumpEstimate
public import Theorems.hex_91.hex_78.Thm_Auto_aux_diagonalSquareRoot_rhoScale_nonneg_bound
public import Theorems.hex_85.hex_d1.Thm_Auto_aux_diagonalSquareRoot_gaussianRescale_bound
public import Theorems.hex_4b.hex_8b.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq
public import Theorems.hex_d1.hex_c7.Thm_Auto_aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (sigma r x : ℝ)
    (hsigma : 0 < sigma) (hr : 0 < r) (hsigma_r : sigma ≤ r) :
    |∫ y : ℝ, gaussianRescale sigma (x - y) * aux_diagonalSquareRoot_rhoScale r y| ≤
      C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 r x := by
  let b : ℝ → ℝ := fun y => scaledBracketBumpReal 2 sigma (x - y)
  let c : ℝ → ℝ := fun y => scaledBracketBumpReal 2 r y
  let K : ℝ := C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay
  have hK : 0 ≤ K := by
    dsimp [K, C_gaussianBumpDecay, C_squareRootGaussianDecay]
    positivity
  have hbcInt : Integrable (fun y : ℝ => b y * c y) := by
    simpa [b, c] using
      aux_diagonalSquareRoot_scaledBracketBumpReal_product_integrable sigma r x hsigma hr
  have hmajorInt : Integrable (fun y : ℝ => K * (b y * c y)) := hbcInt.const_mul K
  have hpoint (y : ℝ) :
      |gaussianRescale sigma (x - y) * aux_diagonalSquareRoot_rhoScale r y| ≤
        K * (b y * c y) := by
    have hg0 : 0 ≤ gaussianRescale sigma (x - y) := by
      unfold gaussianRescale
      exact mul_nonneg (inv_nonneg.mpr hsigma.le) (aux_gaussian_pos _).le
    have hg := aux_diagonalSquareRoot_gaussianRescale_bound sigma (x - y) hsigma 2
    rw [abs_of_nonneg hg0] at hg
    have hg' : gaussianRescale sigma (x - y) ≤ C_gaussianBumpDecay 0 2 * b y := by
      simpa [b] using hg.trans_eq (congrArg (fun z => C_gaussianBumpDecay 0 2 * z)
        (aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq sigma (x - y)).symm)
    have hrho := aux_diagonalSquareRoot_rhoScale_nonneg_bound r y hr
    have hrho' : aux_diagonalSquareRoot_rhoScale r y ≤ C_squareRootGaussianDecay * c y := by
      simpa [c] using hrho.2.trans_eq (congrArg (fun z => C_squareRootGaussianDecay * z)
        (aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq r y).symm)
    have hright : 0 ≤ C_squareRootGaussianDecay * c y := le_trans hrho.1 hrho'
    rw [abs_of_nonneg (mul_nonneg hg0 hrho.1)]
    calc
      gaussianRescale sigma (x - y) * aux_diagonalSquareRoot_rhoScale r y ≤
          gaussianRescale sigma (x - y) * (C_squareRootGaussianDecay * c y) :=
        mul_le_mul_of_nonneg_left hrho' hg0
      _ ≤ (C_gaussianBumpDecay 0 2 * b y) * (C_squareRootGaussianDecay * c y) :=
        mul_le_mul_of_nonneg_right hg' hright
      _ = K * (b y * c y) := by
        dsimp [K]
        ac_rfl
  have hnorm : |∫ y : ℝ, gaussianRescale sigma (x - y) *
      aux_diagonalSquareRoot_rhoScale r y| ≤ ∫ y : ℝ, K * (b y * c y) := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le
        (f := fun y : ℝ => gaussianRescale sigma (x - y) *
          aux_diagonalSquareRoot_rhoScale r y)
        hmajorInt (ae_of_all _ hpoint))
  have hbcnon (y : ℝ) : 0 ≤ b y * c y := by
    dsimp [b, c]
    exact mul_nonneg (aux_scaledBracketBumpReal_nonneg _ _ _ hsigma)
      (aux_scaledBracketBumpReal_nonneg _ _ _ hr)
  have hbcIntNon : 0 ≤ ∫ y : ℝ, b y * c y := integral_nonneg hbcnon
  have hEq : (∫ y : ℝ, b y * c y) =
      ∫ y : ℝ, scaledBracketBumpReal 2 r (0 - y) *
        scaledBracketBumpReal 2 sigma (x - y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [b, c]
    rw [show 0 - y = -y by ring, aux_scaledBracketBumpReal_neg]
    ring
  have htwo := twoBumpEstimate 0 x r sigma 2 2 hr hsigma hsigma_r
    (by norm_num) (by norm_num)
  have hbcBound : ∫ y : ℝ, b y * c y ≤
      C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x := by
    calc
      ∫ y : ℝ, b y * c y = |∫ y : ℝ, b y * c y| := (abs_of_nonneg hbcIntNon).symm
      _ = |∫ y : ℝ, scaledBracketBumpReal 2 r (0 - y) *
          scaledBracketBumpReal 2 sigma (x - y)| := by rw [hEq]
      _ ≤ C_twoBumpEstimate 2 2 * scaledBracketBumpReal (min 2 2) r (0 - x) := htwo
      _ = C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x := by
        rw [show (min (2 : ℝ) 2) = 2 by norm_num, show 0 - x = -x by ring,
          aux_scaledBracketBumpReal_neg]
  calc
    |∫ y : ℝ, gaussianRescale sigma (x - y) * aux_diagonalSquareRoot_rhoScale r y| ≤
        ∫ y : ℝ, K * (b y * c y) := hnorm
    _ = K * ∫ y : ℝ, b y * c y := by rw [integral_const_mul]
    _ ≤ K * (C_twoBumpEstimate 2 2 * scaledBracketBumpReal 2 r x) :=
      mul_le_mul_of_nonneg_left hbcBound hK
    _ = C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 r x := by
      rw [aux_diagonalSquareRoot_scaledBracketBumpReal_two_eq]
      dsimp [K]
      ring
end Auto
