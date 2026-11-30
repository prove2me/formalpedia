-- Prove2me | solution 1 for QseriesFormalization.Ch10.contributes_iff_primeClassAtom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:36:13.766218+00:00
-- url     : https://prove2.me/submissions/20002e90-8646-466f-89f9-3c26ff61c596

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_b5.hex_f8.Thm_QseriesFormalization_Ch10_exists_primeClassAtom_of_contributes
import Theorems.hex_43.hex_ff.Thm_QseriesFormalization_Ch10_contributes_of_primeClassAtom
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c) :
    Contributes x c.toSectorCert ↔
      Nonempty (PrimeClassAtom x ((p - 1) / 10)) := by
  constructor
  · exact exists_primeClassAtom_of_contributes hp hp10 hnorm c o
  · rintro ⟨a⟩
    exact contributes_of_primeClassAtom hp hp10 hnorm c o a
end QseriesFormalization.Ch10
