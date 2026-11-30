-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:36.199208+00:00
-- url     : https://prove2.me/submissions/696f3f00-a15a-4171-b2ea-4431bea3d428

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 1 = 1 := by decide
end QseriesFormalization.Ch10
