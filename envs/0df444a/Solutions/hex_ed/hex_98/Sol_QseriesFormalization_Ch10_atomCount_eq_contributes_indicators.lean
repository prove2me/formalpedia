-- Prove2me | solution 1 for QseriesFormalization.Ch10.atomCount_eq_contributes_indicators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:04:44.453162+00:00
-- url     : https://prove2.me/submissions/b73c7205-a2ad-4a5e-bcf6-a3604289c0dc

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Theorems.hex_ea.hex_e7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_left_or_right
import Theorems.hex_d1.hex_4b.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_left_of_right_not_contributes
import Theorems.hex_d0.hex_39.Thm_QseriesFormalization_Ch10_PrimeFinAtom_eq_right_of_left_not_contributes
import Theorems.hex_45.hex_ca.Thm_QseriesFormalization_Ch10_GeometricSectorCert_reflected_lift
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_b7.hex_32.Thm_QseriesFormalization_Ch10_PhiInt_norm_phi
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_5b.hex_43.Thm_QseriesFormalization_Ch10_PrimeClassAtom_ne_of_conjugate_classes
import Theorems.hex_3b.hex_4e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_packConeAtom
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_b5.hex_f8.Thm_QseriesFormalization_Ch10_exists_primeClassAtom_of_contributes
import Theorems.hex_9a.hex_c6.Thm_QseriesFormalization_Ch10_geometric_at_least_one_contributes
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.GeometricSectorCert.reflected_lift
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.norm_phi
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.PrimeFinAtom.kr_packConeAtom
attribute [local simp] QseriesFormalization.Ch10.detPhi_neg_right
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    atomCount ((p - 1) / 10) =
      (if Contributes x c.toSectorCert then 1 else 0) +
      (if Contributes (PhiInt.star x) c.reflected.toSectorCert then 1 else 0) := by
  by_cases hleft : Contributes x c.toSectorCert
  · rcases exists_primeClassAtom_of_contributes hp hp10 hnorm c o hleft with
      ⟨left⟩
    by_cases hright :
        Contributes (PhiInt.star x) c.reflected.toSectorCert
    · rcases exists_primeClassAtom_of_contributes hp hp10
          (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar hright with
        ⟨right⟩
      have hne := left.ne_of_conjugate_classes hp hp10 hnorm right
      have huniv :
          (Finset.univ : Finset (PrimeFinAtom ((p - 1) / 10))) =
            {left.atom, right.atom} := by
        ext a
        simp only [Finset.mem_univ, true_iff, Finset.mem_insert,
          Finset.mem_singleton]
        exact a.eq_left_or_right hp hp10 hnorm left right
      have hcard : atomCount ((p - 1) / 10) = 2 := by
        rw [← PrimeFinAtom.card_eq_atomCount]
        change (Finset.univ :
          Finset (PrimeFinAtom ((p - 1) / 10))).card = 2
        rw [huniv]
        simp [hne]
      simp [hleft, hright, hcard]
    · have huniv :
          (Finset.univ : Finset (PrimeFinAtom ((p - 1) / 10))) =
            {left.atom} := by
        ext a
        simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
        exact a.eq_left_of_right_not_contributes hp hp10 hnorm c ostar
          left hright
      have hcard : atomCount ((p - 1) / 10) = 1 := by
        rw [← PrimeFinAtom.card_eq_atomCount]
        change (Finset.univ :
          Finset (PrimeFinAtom ((p - 1) / 10))).card = 1
        rw [huniv]
        simp
      simp [hleft, hright, hcard]
  · have hright :
        Contributes (PhiInt.star x) c.reflected.toSectorCert := by
      rcases geometric_at_least_one_contributes hp hp10 hnorm c with h | h
      · exact (hleft h).elim
      · exact h
    rcases exists_primeClassAtom_of_contributes hp hp10
        (by rw [PhiInt.norm_star, hnorm]) c.reflected ostar hright with
      ⟨right⟩
    have huniv :
        (Finset.univ : Finset (PrimeFinAtom ((p - 1) / 10))) =
          {right.atom} := by
      ext a
      simp only [Finset.mem_univ, true_iff, Finset.mem_singleton]
      exact a.eq_right_of_left_not_contributes hp hp10 hnorm c o right hleft
    have hcard : atomCount ((p - 1) / 10) = 1 := by
      rw [← PrimeFinAtom.card_eq_atomCount]
      change (Finset.univ :
        Finset (PrimeFinAtom ((p - 1) / 10))).card = 1
      rw [huniv]
      simp
    simp [hleft, hright, hcard]
end QseriesFormalization.Ch10
