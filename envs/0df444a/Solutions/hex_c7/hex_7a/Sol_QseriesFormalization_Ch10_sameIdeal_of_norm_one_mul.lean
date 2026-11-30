-- Prove2me | solution 1 for QseriesFormalization.Ch10.sameIdeal_of_norm_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:07:09.197352+00:00
-- url     : https://prove2.me/submissions/894ee50a-193c-46a0-9e5d-28237a7799ca

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_2f.hex_84.Thm_QseriesFormalization_Ch10_norm_one_eq_sign_epsUnit_zpow
import Theorems.hex_ab.hex_dc.Thm_QseriesFormalization_Ch10_epsZPowMul_eq_zpow_mul

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (u x : PhiInt) (hu : PhiInt.norm u = 1) :
    sameIdeal x (u * x) := by
  rcases norm_one_eq_sign_epsUnit_zpow u hu with ⟨m, hm | hm⟩
  · refine ⟨m, false, ?_⟩
    change u * x = epsZPowMul m x
    rw [epsZPowMul_eq_zpow_mul, ← hm]
  · refine ⟨m, true, ?_⟩
    change u * x = -(epsZPowMul m x)
    rw [epsZPowMul_eq_zpow_mul, hm]
    ring
end QseriesFormalization.Ch10
