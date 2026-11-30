-- Prove2me | solution 1 for Auto.integralFctKernelAtScale_triple_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:04:49.935971+00:00
-- url     : https://prove2.me/submissions/e6460cd4-3be0-4f0b-a29f-10147f9eb93e

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_1b.hex_fe.Thm_Auto_aux_integralFctKernelAtScale_triple_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution
    (psi : SchwartzMap ℝ ℝ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
        aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹ : ℂ))
      ((volume.restrict (Set.Icc 1 2)).prod volume) :=
  aux_integralFctKernelAtScale_triple_integrable psi s hs
end Auto
