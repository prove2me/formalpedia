-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_orientedSectorNormalization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:33.419362+00:00
-- url     : https://prove2.me/submissions/36cca679-3913-4e3b-b07a-517938653ca6

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_6b.hex_9e.Thm_QseriesFormalization_Ch10_exists_sign_windowComp_zmod5_eq_one
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp10 : p % 10 = 1) {x : PhiInt}
    (hnorm : PhiInt.norm x = -(p : Int)) (c : GeometricSectorCert x) :
    Nonempty (OrientedSectorNormalization (p := p) x c) := by
  have hnormed :
      PhiInt.norm (epsZPowMul (-c.lift) x) = -(p : Int) := by
    rw [norm_epsZPowMul, hnorm]
  rcases exists_sign_windowComp_zmod5_eq_one hp10 hnormed with
    ⟨y, hy, hy5⟩
  exact ⟨⟨y, hy, hy5⟩⟩
end QseriesFormalization.Ch10
