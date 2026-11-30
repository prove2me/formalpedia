-- Prove2me | solution 1 for QseriesFormalization.Ch10.HMExp_eq_E
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:22:31.369776+00:00
-- url     : https://prove2.me/submissions/477898e9-e712-4fd6-8b70-f1c058f90ad0

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k r : Int) : HMExp k r = E k r := by
  unfold HMExp E
  ring
end QseriesFormalization.Ch10
