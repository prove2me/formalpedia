-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.strictAffineObserve_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:33:50.200816+00:00
-- url     : https://prove2.me/submissions/2b610712-4255-4767-91df-77e3a2546eb9

import Definitions.hex_3c.hex_be.Def_V7_Proofs_Stage6StrictDeterministic_Closure
import Definitions.hex_73.hex_9c.Def_V7_Proofs_Stage7StrictRandomizedExpected_MeasurableTrace

set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution (eps : ℝ) (x0 : StrictPoint) :
    Measurable (strictAffineOracle eps x0).observe := by
  apply measurable_comap_iff.mpr
  exact measurable_id.prodMk
    (((measurable_pi_apply 0).sub measurable_const).const_mul _ |>.prodMk
      (measurable_pi_lambda _ fun _ => measurable_const))
end V7.Stage7StrictRandomizedExpected
