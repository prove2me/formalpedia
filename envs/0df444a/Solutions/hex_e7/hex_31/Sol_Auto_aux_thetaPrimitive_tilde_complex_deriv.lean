-- Prove2me | solution 1 for Auto.aux_thetaPrimitive_tilde_complex_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:57:14.68063+00:00
-- url     : https://prove2.me/submissions/24ecaf9d-851d-4983-9098-f344641397da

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
theorem _root_.solution
    (b : windowBasedBumpFunctions) (x : ℝ) :
    deriv (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) x =
      (windowBasedBumpFunctions.theta b x : ℂ) := by
  simpa using (aux_thetaPrimitive_tilde_hasDerivAt b x).ofReal_comp.deriv
end Auto
