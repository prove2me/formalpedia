-- Prove2me | solution 1 for QseriesFormalization.Ch10.BCoeff_not_multiplicative_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:46.689136+00:00
-- url     : https://prove2.me/submissions/dd73f8f7-df09-4cfc-b2e3-a4a5315f87cc

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Theorems.hex_e4.hex_53.Thm_QseriesFormalization_Ch10_B_coeff_1
import Theorems.hex_0e.hex_6e.Thm_QseriesFormalization_Ch10_B_coeff_3
import Theorems.hex_8c.hex_94.Thm_QseriesFormalization_Ch10_B_coeff_34

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution :
    BCoeff 34 ≠ BCoeff 1 * BCoeff 3 := by
  rw [B_coeff_34, B_coeff_1, B_coeff_3]
  norm_num
end QseriesFormalization.Ch10
