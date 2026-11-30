-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_outer_from_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:58.608934+00:00
-- url     : https://prove2.me/submissions/9643cfdd-aafd-4595-8236-f1d36312d74f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_59.hex_fc.Thm_Auto_aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
public import Theorems.hex_26.hex_c3.Thm_Auto_aux_caseTwo_scratch_finite_multiset_integral_bridge

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (R : ℝ → ℝ)
    (hrep : nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)))) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination *
        (P.map fun q => ∫ p : ℝ,
          |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
            aux_kernelBracketProduct q j (v.1 - p, v.2 - p))).sum := by
  let rho : ℝ → ℝ := fun p => |R p|
  let H : ℝ → ℝ := fun p =>
    |aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p)|
  let B : (SequencePair × Fin 2) → ℝ → ℝ := fun q p =>
    ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p)
  have hHbound (p : ℝ) : H p ≤ C_hKernelDerivativeEstimateGaussianDomination *
      (P.map fun q => B q p).sum := by
    dsimp [H, B]
    exact hP.2.2 (v.1 - p, v.2 - p) j
  have hbridge := scratch_finite_multiset_integral_bridge P
    C_hKernelDerivativeEstimateGaussianDomination rho H B
    aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg (fun p => abs_nonneg _)
    (fun p => abs_nonneg _) hHbound (by
      intro q hq
      simpa [rho, B] using hint q hq)
  calc
    |nMultiplier γ hkn ι i j v| =
        |∫ p : ℝ, R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p)| := by
      rw [hrep]
    _ ≤ ∫ p : ℝ, |R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p)| :=
      abs_integral_le_integral_abs
    _ = ∫ p : ℝ, rho p * H p := by
      apply integral_congr_ae
      filter_upwards [] with p
      simp [rho, H, abs_mul]
    _ ≤ C_hKernelDerivativeEstimateGaussianDomination *
        (P.map fun q => ∫ p : ℝ, rho p * B q p).sum := hbridge
    _ = C_hKernelDerivativeEstimateGaussianDomination *
        (P.map fun q => ∫ p : ℝ,
          |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
            aux_kernelBracketProduct q j (v.1 - p, v.2 - p))).sum := by
      rfl
end Auto.aux_caseTwo
