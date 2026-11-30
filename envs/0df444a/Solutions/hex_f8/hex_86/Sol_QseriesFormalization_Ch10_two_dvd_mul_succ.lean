-- Prove2me | solution 1 for QseriesFormalization.Ch10.two_dvd_mul_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:01:06.761552+00:00
-- url     : https://prove2.me/submissions/1b90f704-eff0-4d4f-ba0e-baf6d2b383e5

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (r : Int) : 2 ∣ r * (r + 1) :=
  (Int.even_mul_succ_self r).two_dvd
end QseriesFormalization.Ch10
