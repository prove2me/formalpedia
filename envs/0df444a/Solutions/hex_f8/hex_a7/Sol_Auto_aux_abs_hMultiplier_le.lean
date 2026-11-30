-- Prove2me | solution 1 for Auto.aux_abs_hMultiplier_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:04.978407+00:00
-- url     : https://prove2.me/submissions/6138f656-4c9e-4ad9-8b79-408549d7ad95

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_46.hex_a0.Thm_Auto_aux_abs_gaussianDifference_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    |hMultiplier γ i j v| ≤
      |sMultiplier γ i j v.1| * |sMultiplier γ i j v.2| +
        gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by
  unfold hMultiplier
  calc
    |sMultiplier γ i j v.1 * sMultiplier γ i j v.2 - gaussianDifference γ i j v| ≤
        |sMultiplier γ i j v.1 * sMultiplier γ i j v.2| +
          |gaussianDifference γ i j v| := by
            simpa using (abs_sub_le (sMultiplier γ i j v.1 * sMultiplier γ i j v.2) 0
              (gaussianDifference γ i j v))
    _ = |sMultiplier γ i j v.1| * |sMultiplier γ i j v.2| +
          |gaussianDifference γ i j v| := by rw [abs_mul]
    _ ≤ |sMultiplier γ i j v.1| * |sMultiplier γ i j v.2| +
          (gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v) := by
      gcongr
      exact aux_abs_gaussianDifference_le γ i j v
    _ = |sMultiplier γ i j v.1| * |sMultiplier γ i j v.2| +
        gammaGaussian γ i (j - 1) v + gammaGaussian γ i j v := by ring
end Auto
