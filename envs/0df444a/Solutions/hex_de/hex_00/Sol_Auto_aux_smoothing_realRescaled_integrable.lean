-- Prove2me | solution 1 for Auto.aux_smoothing_realRescaled_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:01.428868+00:00
-- url     : https://prove2.me/submissions/298fee59-8ab1-4514-8f36-8cb0945fd571

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (psi : ℝ → ℝ) (t : ℝ)
    (hpsi : Integrable psi) (ht : 0 < t) :
    Integrable (aux_realRescaled t psi) := by
  unfold aux_realRescaled
  convert (hpsi.comp_mul_left' (inv_ne_zero ht.ne')).const_mul t⁻¹ using 1
end Auto
