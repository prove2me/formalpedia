-- Prove2me | solution 1 for QseriesFormalization.Ch10.BCoeff_ne_zero_norm_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:35:39.831463+00:00
-- url     : https://prove2.me/submissions/a2f16161-e95a-41f2-a9bd-fb158f52a115

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Theorems.hex_50.hex_43.Thm_QseriesFormalization_Ch10_ACoeff_ne_zero_norm_support
import Theorems.hex_32.hex_14.Thm_QseriesFormalization_Ch10_DCoeff_ne_zero_norm_support

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (N : Nat) (h : BCoeff N ≠ 0) :
    ∃ x : PhiInt, InL x ∧ PhiInt.norm x = -(10 * ↑N + 1) := by
  unfold BCoeff at h
  by_cases hD : DCoeff N = 0
  · have hA : ACoeff N ≠ 0 := by omega
    exact ACoeff_ne_zero_norm_support N hA
  · exact DCoeff_ne_zero_norm_support N hD
end QseriesFormalization.Ch10
