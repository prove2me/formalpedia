-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereApplyReversal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:16.917512+00:00
-- url     : https://prove2.me/submissions/e6c2be73-58fa-4060-a0ec-342200d1ed03

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (reverse : Bool) :
    MeasurePreserving (hardSphereApplyReversal reverse)
      (volume : Measure (HSPosition 3))
      (volume : Measure (HSPosition 3)) := by
  cases reverse
  · change MeasurePreserving (fun x : HSPosition 3 => x) volume volume
    exact MeasurePreserving.id volume
  · change MeasurePreserving (fun x : HSPosition 3 => -x) volume volume
    exact Measure.measurePreserving_neg volume
end HsVirial
