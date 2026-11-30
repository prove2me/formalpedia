-- Prove2me | solution 1 for Sqrt6KissingBound.measurableSet_standardBicone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:14:13.118293+00:00
-- url     : https://prove2.me/submissions/915e5bc3-483a-434f-ba05-cf4313cf82db

import Definitions.hex_94.hex_29.Def_Sqrt6KissingBound_BiconeVolume
import Definitions.hex_f9.hex_2e.Def_Sqrt6KissingBound_VolumePacking
import Definitions.hex_ed.hex_bf.Def_Sqrt6KissingBound_CenteredBicone
import Theorems.hex_2a.hex_c2.Thm_Sqrt6KissingBound_measurableSet_lowerBicone
import Theorems.hex_04.hex_85.Thm_Sqrt6KissingBound_measurableSet_upperBicone


set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
namespace Sqrt6KissingBound
theorem _root_.solution (k : ℕ) : MeasurableSet (standardBicone k) :=
  (measurableSet_lowerBicone k).union (measurableSet_upperBicone k)
end Sqrt6KissingBound
