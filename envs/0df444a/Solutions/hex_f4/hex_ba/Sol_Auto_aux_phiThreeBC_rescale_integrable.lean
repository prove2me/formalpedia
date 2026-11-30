-- Prove2me | solution 1 for Auto.aux_phiThreeBC.rescale_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:40:12.149141+00:00
-- url     : https://prove2.me/submissions/44536967-d558-495b-abfd-d96e5e3bc7c8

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
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (f : SchwartzMap ℝ ℝ) (t : ℝ)
    (ht : 0 < t) :
    Integrable (aux_realRescaled t (fun x ↦ f x)) := by
  unfold aux_realRescaled
  convert (f.integrable.comp_mul_left' (inv_ne_zero ht.ne')).const_mul t⁻¹ using 1
end Auto.aux_phiThreeBC
