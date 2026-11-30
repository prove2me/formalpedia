-- Prove2me | solution 1 for QseriesFormalization.Ch10.two_mul_E
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:05:37.966247+00:00
-- url     : https://prove2.me/submissions/34d4dae1-4ea9-4be3-ba1b-50dd9429ae4d

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Theorems.hex_25.hex_53.Thm_QseriesFormalization_Ch10_Q_eq_two_mul_E

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k r : Int) : 2 * E k r = Q k r := by
  linarith [Q_eq_two_mul_E k r]
end QseriesFormalization.Ch10
