-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_outer_scaled_from_occurrences
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:58.231906+00:00
-- url     : https://prove2.me/submissions/be1dcf44-9932-4278-a6fc-8bea16a6020f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_59.hex_fc.Thm_Auto_aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
public import Theorems.hex_d1.hex_86.Thm_Auto_aux_caseTwo_scratch_caseTwo_outer_from_occurrences
public import Theorems.hex_da.hex_60.Thm_Auto_aux_caseTwo_scratch_multiset_sum_le_scaled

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
    (R : ℝ → ℝ) (D : ℝ) (S : (SequencePair × Fin 2) → ℝ)
    (hrep : nMultiplier γ hkn ι i j v = ∫ p : ℝ,
      R p * aux_diagonalDerivative (hMultiplier γ i j) (v.1 - p, v.2 - p))
    (hint : ∀ q ∈ P, Integrable (fun p : ℝ =>
      |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))))
    (hD : 0 ≤ D)
    (hocc : ∀ q ∈ P,
      (∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) ≤ D * S q) :
    |nMultiplier γ hkn ι i j v| ≤
      C_hKernelDerivativeEstimateGaussianDomination * D * (P.map S).sum := by
  have _hD : 0 ≤ D := hD
  have houter := scratch_caseTwo_outer_from_occurrences γ hkn ι i j v P hP R hrep hint
  have hsum := scratch_multiset_sum_le_scaled P
    (fun q => ∫ p : ℝ, |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
      aux_kernelBracketProduct q j (v.1 - p, v.2 - p))) S D hocc
  calc
    |nMultiplier γ hkn ι i j v| ≤
        C_hKernelDerivativeEstimateGaussianDomination *
          (P.map fun q => ∫ p : ℝ,
            |R p| * (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
              aux_kernelBracketProduct q j (v.1 - p, v.2 - p))).sum := houter
    _ ≤ C_hKernelDerivativeEstimateGaussianDomination * (D * (P.map S).sum) :=
      mul_le_mul_of_nonneg_left hsum aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
    _ = C_hKernelDerivativeEstimateGaussianDomination * D * (P.map S).sum := by ring
end Auto.aux_caseTwo
