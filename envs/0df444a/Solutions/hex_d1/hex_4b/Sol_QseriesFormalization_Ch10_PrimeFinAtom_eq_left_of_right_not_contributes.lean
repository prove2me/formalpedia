-- Prove2me | solution 1 for QseriesFormalization.Ch10.PrimeFinAtom.eq_left_of_right_not_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:41:58.893222+00:00
-- url     : https://prove2.me/submissions/faa57ac8-8621-441f-9cc9-a3d6159a90f4

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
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
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (hright : ¬ Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (a : PrimeFinAtom ((p - 1) / 10)) :
    a = left.atom := by
  rcases a.class_cover hp hp10 hnorm with hleft | hrightClass
  · exact (left.atom_eq ⟨a, hleft⟩).symm
  · exfalso
    apply hright
    apply contributes_of_primeClassAtom hp hp10
      (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar
    exact ⟨a, hrightClass⟩
end PrimeFinAtom
end QseriesFormalization.Ch10
