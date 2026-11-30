-- Prove2me | solution 1 for Auto.aux_phiThree.icoC_fourier_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:08:43.343757+00:00
-- url     : https://prove2.me/submissions/ba120afb-8986-4dc8-99fe-da8cb53dc799

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_1c.hex_af.Thm_Auto_aux_phiThree_icoC_measurable
public import Theorems.hex_20.hex_fe.Thm_Auto_aux_phiThree_icoC_moment_integrable
public import Theorems.hex_09.hex_86.Thm_Auto_aux_phiThree_icoC_moment
public import Theorems.hex_20.hex_98.Thm_Auto_aux_norm_iteratedDeriv_fourier_le_moment


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThree
namespace Auto.aux_phiThree
theorem _root_.solution (q : ℕ) (x : ℝ) :
    ‖iteratedDeriv q (FourierTransform.fourier icoC) x‖ ≤
      (2 * Real.pi) ^ q / (q + 1 : ℝ) := by
  apply (Auto.aux_norm_iteratedDeriv_fourier_le_moment
    icoC q ?_ ?_ x).trans_eq ?_
  · exact icoC_measurable.aestronglyMeasurable
  · intro j hj
    simpa only [norm_smul, Real.norm_eq_abs, abs_pow] using
      (icoC_moment_integrable j).norm
  · rw [icoC_moment]
    ring
end Auto.aux_phiThree
