-- Prove2me | solution 1 for QseriesFormalization.Ch10.PrimeFinAtom.eq_right_of_left_not_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:43:02.92651+00:00
-- url     : https://prove2.me/submissions/1cf3978c-935f-4133-ba69-8b7442d231b4

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_93.hex_26.Thm_QseriesFormalization_Ch10_PrimeClassAtom_atom_eq
import Theorems.hex_2a.hex_af.Thm_QseriesFormalization_Ch10_PrimeFinAtom_class_cover
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_43.hex_ff.Thm_QseriesFormalization_Ch10_contributes_of_primeClassAtom


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace PrimeFinAtom
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10))
    (hleft : ¬ Contributes x c.toSectorCert)
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = right.atom := by
  rcases a.class_cover hp hp10 hnorm with hleftClass | hright
  · exfalso
    apply hleft
    exact contributes_of_primeClassAtom hp hp10 hnorm c o ⟨a, hleftClass⟩
  · exact (right.atom_eq ⟨a, hright⟩).symm
end PrimeFinAtom
end QseriesFormalization.Ch10
