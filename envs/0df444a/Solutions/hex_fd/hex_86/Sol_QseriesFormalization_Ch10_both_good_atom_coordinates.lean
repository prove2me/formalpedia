-- Prove2me | solution 1 for QseriesFormalization.Ch10.both_good_atom_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:16.2489+00:00
-- url     : https://prove2.me/submissions/125ea971-b6ca-4d1b-a85d-0a9cadfd269e

import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Mathlib.Tactic
import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Theorems.hex_a6.hex_ed.Thm_QseriesFormalization_Ch10_toF4_eq_phiF4_of_ne_zero_discreteLog_eq_two
import Theorems.hex_45.hex_ca.Thm_QseriesFormalization_Ch10_GeometricSectorCert_reflected_lift
import Theorems.hex_f3.hex_cf.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_lambda_eq_neg_iota
import Theorems.hex_54.hex_08.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_norm_eq_neg_prime
import Theorems.hex_38.hex_ab.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_sameWindowSign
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
import Theorems.hex_e0.hex_6d.Thm_QseriesFormalization_Ch10_PhiInt_norm_eps
import Theorems.hex_e3.hex_ad.Thm_QseriesFormalization_Ch10_PhiInt_norm_neg
import Theorems.hex_b7.hex_32.Thm_QseriesFormalization_Ch10_PhiInt_norm_phi
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_93.hex_26.Thm_QseriesFormalization_Ch10_PrimeClassAtom_atom_eq
import Theorems.hex_3b.hex_4e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_packConeAtom
import Theorems.hex_ca.hex_1e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_mem_L
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_86.hex_cb.Thm_QseriesFormalization_Ch10_PrimeFinAtom_sameWindowSign
import Theorems.hex_60.hex_4d.Thm_QseriesFormalization_Ch10_PrimeFinAtom_spec
import Theorems.hex_59.hex_64.Thm_QseriesFormalization_Ch10_beta_even_r_of_toF4_eq_phiF4
import Theorems.hex_ee.hex_8a.Thm_QseriesFormalization_Ch10_both_contribute_iff_iota_eq_one
import Theorems.hex_c7.hex_82.Thm_QseriesFormalization_Ch10_conjAtom_cones_iff
import Theorems.hex_da.hex_74.Thm_QseriesFormalization_Ch10_conj_atom_identity
import Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_40.hex_d3.Thm_QseriesFormalization_Ch10_eq_oriented_of_sameIdeal_mem_L_sameWindowSign
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_09.hex_de.Thm_QseriesFormalization_Ch10_norm_beta
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
import Theorems.hex_91.hex_96.Thm_QseriesFormalization_Ch10_sameIdeal_star
import Theorems.hex_21.hex_de.Thm_QseriesFormalization_Ch10_sameIdeal_trans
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
    (hleft : Contributes x c.toSectorCert)
    (hright : Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10)) :
    ∃ k t : Int,
      left.atom.kr = (k, 2 * t) ∧
        right.atom.kr = (t, 2 * k) := by
  have hiota : iotaCert x c.toSectorCert = 1 :=
    (both_contribute_iff_iota_eq_one hp hp10 hnorm c).1 ⟨hleft, hright⟩
  have hleft_oriented : left.atom.beta = o.oriented :=
    eq_oriented_of_sameIdeal_mem_L_sameWindowSign c o
      left.atom.sameWindowSign left.atom.mem_L left.same
  have horient_norm := o.norm_eq_neg_prime hnorm
  have horient_nonzero : toF4 o.oriented ≠ (0, 0) :=
    split_prime_mod2_nonzero hp hp10 (Or.inr horient_norm)
  have hlambda := o.lambda_eq_neg_iota hp hp10 hnorm
  have hlambda_two : lambdaOf o.oriented = 2 := by
    rw [hlambda, hiota]
    decide
  have horient_f4 : toF4 o.oriented = phiF4 :=
    toF4_eq_phiF4_of_ne_zero_discreteLog_eq_two
      (toF4 o.oriented) horient_nonzero hlambda_two
  rcases hkr : left.atom.kr with ⟨k, r⟩
  have hleft_beta : left.atom.beta = beta k r := by
    simp only [PrimeFinAtom.beta]
    rw [hkr]
  have hbeta_f4 : toF4 (beta k r) = phiF4 := by
    rw [← hleft_beta, hleft_oriented]
    exact horient_f4
  have heven : Even r := beta_even_r_of_toF4_eq_phiF4 k r hbeta_f4
  rcases heven with ⟨t, ht⟩
  have hrt : r = 2 * t := by omega
  have hleft_kr : left.atom.kr = (k, 2 * t) := by
    rw [hkr, hrt]
  have hleft_cone : InCones k (2 * t) := by
    have h := (PrimeFinAtom.spec left.atom).1
    rw [hleft_kr] at h
    exact h
  have hleft_E : E k (2 * t) = (((p - 1) / 10 : Nat) : Int) := by
    have h := (PrimeFinAtom.spec left.atom).2
    rw [hleft_kr] at h
    exact h
  have hstar_class :
      sameIdeal (PhiInt.star x) (PhiInt.star (beta k (2 * t))) := by
    have h := sameIdeal_star left.same
    rw [hleft_beta, hrt] at h
    exact h
  have hswap_class :
      sameIdeal (PhiInt.star (beta k (2 * t))) (beta t (2 * k)) := by
    refine ⟨1, true, ?_⟩
    change beta t (2 * k) =
      -(epsZPowMul 1 (PhiInt.star (beta k (2 * t))))
    simp only [epsZPowMul, epsNatMul]
    rw [epsMul_eq_mul]
    exact (conj_atom_identity k t).symm
  have hcandidate_class :
      sameIdeal (PhiInt.star x) (beta t (2 * k)) :=
    sameIdeal_trans hstar_class hswap_class
  have hcandidate_cone : InCones t (2 * k) :=
    (conjAtom_cones_iff k t).mp hleft_cone
  have hnorm_swap :
      PhiInt.norm (beta t (2 * k)) = PhiInt.norm (beta k (2 * t)) := by
    rw [← conj_atom_identity k t, PhiInt.norm_neg, PhiInt.norm_mul,
      PhiInt.norm_eps, PhiInt.norm_star]
    ring
  have hcandidate_E :
      E t (2 * k) = (((p - 1) / 10 : Nat) : Int) := by
    have hleft_norm_formula := norm_beta k (2 * t)
    have hright_norm_formula := norm_beta t (2 * k)
    omega
  let candidate := PrimeFinAtom.packConeAtom t (2 * k)
    hcandidate_cone hcandidate_E
  have hcandidate_kr : candidate.kr = (t, 2 * k) := by
    exact PrimeFinAtom.kr_packConeAtom t (2 * k)
      hcandidate_cone hcandidate_E
  have hcandidate_beta : candidate.beta = beta t (2 * k) := by
    simp only [PrimeFinAtom.beta]
    rw [hcandidate_kr]
  let candidateClass :
      PrimeClassAtom (PhiInt.star x) ((p - 1) / 10) := {
    atom := candidate
    same := by
      rw [hcandidate_beta]
      exact hcandidate_class
  }
  have hright_atom : right.atom = candidate :=
    right.atom_eq candidateClass
  refine ⟨k, t, by simpa only [hkr] using hleft_kr, ?_⟩
  rw [hright_atom]
  exact hcandidate_kr
end QseriesFormalization.Ch10
