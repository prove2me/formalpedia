-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.hardObserve_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:01.464578+00:00
-- url     : https://prove2.me/submissions/f8d06d81-2b87-494e-8e64-b8cc00db8bf5

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) (H : ℝ) :
    Measurable (Stage6StrictDeterministic.hardOracle eps x0 H).observe := by
  have hz : Measurable (fun x : StrictPoint => x 0 - x0 0) :=
    (measurable_pi_apply 0).sub measurable_const
  have hH : MeasurableSet {x : StrictPoint | x 0 - x0 0 ≤ H} :=
    hz measurableSet_Iic
  have h3H : MeasurableSet {x : StrictPoint | x 0 - x0 0 ≤ 3 * H} :=
    hz measurableSet_Iic
  have hvalue : Measurable (strictHardFamily eps x0 H) := by
    unfold strictHardFamily
    exact (measurable_const.mul hz).ite hH
      (((measurable_const.mul hz).add
        (measurable_const.mul ((hz.sub measurable_const).pow_const 2))).ite h3H
        ((measurable_const.mul hz).sub measurable_const))
  have hslope : Measurable (fun x : StrictPoint =>
      Stage6StrictDeterministic.hardSlope eps H (x 0 - x0 0)) := by
    unfold Stage6StrictDeterministic.hardSlope
    exact measurable_const.ite hH
      ((measurable_const.mul ((hz.div_const H).sub measurable_const)).ite h3H
        measurable_const)
  apply measurable_comap_iff.mpr
  exact measurable_id.prodMk
    (hvalue.prodMk (measurable_pi_lambda _ fun _ => hslope))
end V7.Stage7StrictRandomizedExpected
