-- Prove2me | solution 1 for Auto.aux_phiFour_T_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:05:34.293511+00:00
-- url     : https://prove2.me/submissions/7970ef69-4e72-45f5-a678-dce223b4718b

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_77.hex_8b.Thm_Auto_aux_thetaPrimitive_T_tilde_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) :
    aux_sd_T (windowBasedBumpFunctions.phiFour b k) =
      fun x : ℝ => (2 : ℝ) ^ k *
        (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
          (2 : ℝ) ^ (-k) *
            windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k))) := by
  funext x
  change deriv (fun y : ℝ => y * ((2 : ℝ) ^ k *
      windowBasedBumpFunctions.thetaTilde b (y - (2 : ℝ) ^ (-k)))) x =
    (2 : ℝ) ^ k *
      (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) (x - (2 : ℝ) ^ (-k)) +
        (2 : ℝ) ^ (-k) *
          windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k)))
  have hshift : HasDerivAt (fun y : ℝ => y - (2 : ℝ) ^ (-k)) 1 x := by
    simpa using (hasDerivAt_id x).sub_const ((2 : ℝ) ^ (-k))
  have hbase := aux_thetaPrimitive_tilde_hasDerivAt b (x - (2 : ℝ) ^ (-k))
  have hraw := hbase.comp x hshift
  have htranslate : HasDerivAt
      (fun y : ℝ => windowBasedBumpFunctions.thetaTilde b (y - (2 : ℝ) ^ (-k)))
      (windowBasedBumpFunctions.theta b (x - (2 : ℝ) ^ (-k))) x := by
    simpa [Function.comp_def] using hraw
  have hderiv := ((hasDerivAt_id x).mul
    ((hasDerivAt_const x ((2 : ℝ) ^ k)).mul htranslate)).deriv
  change deriv (id * ((fun _ : ℝ => (2 : ℝ) ^ k) *
      fun y : ℝ => windowBasedBumpFunctions.thetaTilde b
        (y - (2 : ℝ) ^ (-k)))) x = _
  have hderiv' :
      deriv (id * ((fun _ : ℝ => (2 : ℝ) ^ k) *
        fun y : ℝ => windowBasedBumpFunctions.thetaTilde b
          (y - (2 : ℝ) ^ (-k)))) x =
        (2 : ℝ) ^ k * windowBasedBumpFunctions.thetaTilde b
          (x - (2 : ℝ) ^ (-k)) +
        x * ((2 : ℝ) ^ k * windowBasedBumpFunctions.theta b
          (x - (2 : ℝ) ^ (-k))) := by
    simpa only [Pi.mul_apply, id_eq, zero_mul, zero_add, one_mul] using hderiv
  rw [aux_thetaPrimitive_T_tilde_eq]
  exact hderiv'.trans (by ring)
end Auto
