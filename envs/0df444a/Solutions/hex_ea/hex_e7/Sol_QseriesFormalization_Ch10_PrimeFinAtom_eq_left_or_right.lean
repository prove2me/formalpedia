-- Prove2me | solution 1 for QseriesFormalization.Ch10.PrimeFinAtom.eq_left_or_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:33:46.302227+00:00
-- url     : https://prove2.me/submissions/674199ec-1586-450c-8c06-b7bf61400d4e

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_93.hex_26.Thm_QseriesFormalization_Ch10_PrimeClassAtom_atom_eq
import Theorems.hex_2a.hex_af.Thm_QseriesFormalization_Ch10_PrimeFinAtom_class_cover
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace PrimeFinAtom
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10))
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = left.atom ∨ a = right.atom := by
  rcases a.class_cover hp hp10 hnorm with hleft | hright
  · left
    exact (left.atom_eq ⟨a, hleft⟩).symm
  · right
    exact (right.atom_eq ⟨a, hright⟩).symm
end PrimeFinAtom
end QseriesFormalization.Ch10
