-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:28:41.403246+00:00
-- url     : https://prove2.me/submissions/26369dfe-6d02-4dce-a750-a74305c964aa

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 0 = -1 := by decide
end QseriesFormalization.Ch10
