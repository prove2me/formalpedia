-- Prove2me | solution 1 for QseriesFormalization.Ch10.B_coeff_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:31:52.902624+00:00
-- url     : https://prove2.me/submissions/d1a36ef8-0c7d-4114-8081-b607a6dccd45

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 4000000
set_option maxRecDepth 2000
namespace QseriesFormalization.Ch10
theorem _root_.solution : BCoeff 7 = 1 := by decide
end QseriesFormalization.Ch10
