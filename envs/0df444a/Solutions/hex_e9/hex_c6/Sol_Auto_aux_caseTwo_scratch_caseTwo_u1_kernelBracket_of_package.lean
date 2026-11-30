-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_u1_kernelBracket_of_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:14.8248+00:00
-- url     : https://prove2.me/submissions/7e7f4aca-3eaf-420d-90dc-568d9b78fbfd

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_24.hex_1d.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_kernelBracket
public import Theorems.hex_aa.hex_9f.Thm_Auto_aux_caseTwo_scratch_negative_distanceBall_sqrt_scale_le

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
    (γ : GeometricParameters n) (i : Fin γ.k) (ι : MultiplierIndex γ)
    (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (hqu : q.2 = 1)
    (w0 w1 lambda : ℝ)
    (hlambda : lambda = (2 : ℝ) ^ (ι.1.1 + 1) *
      γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) :
    (∫ p : ℝ, scaledBracketBump 2 lambda p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) ≤
      4 * C_twoBumpEstimate 2 2 *
        scaledBracketBump 2 (q.1 0 j)
          (W q.2 (w0 - w1, w0 + w1)).1 *
        scaledBracketBump 2 (q.1 1 j)
          (W q.2 (w0 - w1, w0 + w1)).2 := by
  rcases hP.1 q hqmem with ⟨hq0, hq1⟩
  have hq0pos : 0 < q.1 0 j := (hq0.1 j).1
  have hq1pos : 0 < q.1 1 j := (hq1.1 j).1
  have hlambda_pos : 0 < lambda := by
    rw [hlambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hscale : Real.sqrt 2 * lambda ≤ q.1 0 j := by
    rw [hlambda]
    exact scratch_negative_distanceBall_sqrt_scale_le (γ.scales_spaced i 1) hq0
      ι.1.1 hnegative j
  exact scratch_caseTwo_u1_kernelBracket q j w0 w1 lambda hqu hq0pos hq1pos
    hlambda_pos hscale
end Auto.aux_caseTwo
