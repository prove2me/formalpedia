-- Prove2me | solution 1 for QEC.Distillation.HH18Parameterized.routedDepthScheduleExpectedYield_five_sixths_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T05:01:34.40581+00:00
-- url     : https://prove2.me/submissions/f95ee0eb-1779-43d3-954d-e69e255f32a6

import Definitions.hex_ea.hex_12.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_PathYield
import Definitions.hex_ca.hex_eb.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_Schedule
import Theorems.hex_45.hex_ea.Thm_QEC_Distillation_HH18Parameterized_routedDepthPooledYield_five_sixths_le


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open scoped BigOperators
open Triorthogonal.BH12NoisyInjection
open Triorthogonal.BH12NoisyInjection.OneQubit
attribute [local instance 100] Fintype.ofFinite
namespace QEC.Distillation.HH18Parameterized
theorem _root_.solution {w r m : Nat}
    (h : Admissible w r m) (hdegree : 3 * r < m)
    (epsilon : HH18NoisyInput.DiagonalErrorRate)
    (hsmall : routedDepthInitialSmallDomain w r m epsilon)
    (depth : Nat) :
    (5 / 6 : ℝ) ≤ (routedDepthScheduleExpectedYield h hdegree epsilon hsmall depth : ℝ) :=
  routedDepthPooledYield_five_sixths_le h hdegree epsilon hsmall depth
end QEC.Distillation.HH18Parameterized
