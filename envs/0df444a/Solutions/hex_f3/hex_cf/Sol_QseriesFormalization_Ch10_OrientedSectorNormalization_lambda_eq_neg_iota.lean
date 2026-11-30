-- Prove2me | solution 1 for QseriesFormalization.Ch10.OrientedSectorNormalization.lambda_eq_neg_iota
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:06.407137+00:00
-- url     : https://prove2.me/submissions/80c11ce3-f0fb-4f7b-a76c-0ff270febd80

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_93.hex_91.Thm_QseriesFormalization_Ch10_lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
import Theorems.hex_8c.hex_e7.Thm_QseriesFormalization_Ch10_lambdaOf_neg


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace OrientedSectorNormalization
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    {c : GeometricSectorCert x}
    (o : OrientedSectorNormalization (p := p) x c) :
    lambdaOf o.oriented = -iotaCert x c.toSectorCert := by
  have hshift :=
    lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime hp hp10 hnorm (-c.lift)
  rcases o.eq_normalized_or_neg with h | h
  · rw [h, hshift]
    unfold iotaCert GeometricSectorCert.toSectorCert
    push_cast
    ring
  · rw [h, lambdaOf_neg, hshift]
    unfold iotaCert GeometricSectorCert.toSectorCert
    push_cast
    ring
end OrientedSectorNormalization
end QseriesFormalization.Ch10
