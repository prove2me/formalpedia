-- Prove2me | solution 1 for QseriesFormalization.Ch10.both_contribute_iff_iota_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:40:45.695198+00:00
-- url     : https://prove2.me/submissions/14511023-75d7-4f27-841d-c10a832e329e

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_6b.hex_bb.Thm_QseriesFormalization_Ch10_geometric_iota_reflection
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    (Contributes x c.toSectorCert ∧
      Contributes (PhiInt.star x) c.reflected.toSectorCert) ↔
      iotaCert x c.toSectorCert = 1 := by
  have href := geometric_iota_reflection hp hp10 hnorm c
  unfold Contributes
  rw [href]
  have hfinite : ∀ i : ZMod 3,
      (i ≠ 2 ∧ -i - 1 ≠ 2) ↔ i = 1 := by decide
  exact hfinite (iotaCert x c.toSectorCert)
end QseriesFormalization.Ch10
