-- Prove2me | Theorems.hex_01.hex_3d.Thm_QseriesFormalization_Ch10_norm_prime_two_orbits
-- name    : QseriesFormalization.Ch10.norm_prime_two_orbits
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:19:25.950651+00:00
-- url     : https://prove2.me/theorems/013d5463-ea4e-5fff-b4b2-24ffb7f98f2f
-- title:
--   Ch10: norm prime two orbits
-- statement:
--   Every two elements of norm `-p` differ either within one norm-one orbit or
--   after conjugating one of them.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L249-L274
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L249-L274

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.norm_prime_two_orbits
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int)) :
    (∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * x) ∨
      (∃ u : PhiInt, PhiInt.norm u = 1 ∧ y = u * PhiInt.star x) := by sorry
