-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.hardGradientMagnitude_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:59.368862+00:00
-- url     : https://prove2.me/submissions/dee16bca-d59b-4f72-9dcc-7f6c04a4d338

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ) :
    Measurable (fun x : StrictPoint =>
      |(hardOracle eps x0 H).gradient x 0|) := by
  have hz : Measurable (fun x : StrictPoint => x 0 - x0 0) :=
    (measurable_pi_apply 0).sub measurable_const
  have hH : MeasurableSet {x : StrictPoint | x 0 - x0 0 ≤ H} :=
    hz measurableSet_Iic
  have h3H : MeasurableSet {x : StrictPoint | x 0 - x0 0 ≤ 3 * H} :=
    hz measurableSet_Iic
  have hslope : Measurable (fun x : StrictPoint => hardSlope eps H (x 0 - x0 0)) := by
    unfold hardSlope
    exact measurable_const.ite hH
      ((measurable_const.mul ((hz.div_const H).sub measurable_const)).ite h3H
        measurable_const)
  exact hslope.abs
end V7.Stage7StrictRandomizedExpected
