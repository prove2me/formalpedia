-- Prove2me | solution 1 for QseriesFormalization.Ch10.one_atom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:47:07.389963+00:00
-- url     : https://prove2.me/submissions/30d6e267-260b-450a-9edf-1df72de9b74e

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Theorems.hex_de.hex_02.Thm_QseriesFormalization_Ch10_epsZPowMul_opposite_of_ne_zero
import Theorems.hex_dc.hex_8c.Thm_QseriesFormalization_Ch10_oppositeWindowSign_neg
import Theorems.hex_8c.hex_2a.Thm_QseriesFormalization_Ch10_sameWindowSign_not_opposite
import Theorems.hex_3c.hex_0c.Thm_QseriesFormalization_Ch10_sameWindowSign_beta_of_inCones
import Theorems.hex_e5.hex_c0.Thm_QseriesFormalization_Ch10_neg_not_in_L
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_29.hex_e0.Thm_QseriesFormalization_Ch10_beta_mem_L
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd


section
namespace QseriesFormalization
namespace Ch10
private theorem beta_injective {k r k' r' : Int}
    (h : beta k r = beta k' r') : k = k' ∧ r = r' := by
  have ha := congrArg PhiInt.a h
  have hb := congrArg PhiInt.b h
  simp only [beta, PhiInt.mk_a, PhiInt.mk_b] at ha hb
  omega
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : ∀ (k r k' r' : Int),
    InCones k r → InCones k' r' →
    sameIdeal (beta k r) (beta k' r') →
    PhiInt.norm (beta k r) = PhiInt.norm (beta k' r') →
    k = k' ∧ r = r' := by
  intro k r k' r' hk hk' hassoc _hnorm
  have hsign := sameWindowSign_beta_of_inCones hk
  have hsign' := sameWindowSign_beta_of_inCones hk'
  rcases hassoc with ⟨m, negative, hrel⟩
  by_cases hm : m = 0
  · subst m
    cases negative with
    | false =>
        change beta k' r' = epsZPowMul 0 (beta k r) at hrel
        simp [epsZPowMul, epsNatMul] at hrel
        exact beta_injective hrel.symm
    | true =>
        change beta k' r' = -(epsZPowMul 0 (beta k r)) at hrel
        simp [epsZPowMul, epsNatMul] at hrel
        have hL' : InL (-(beta k r)) := by
          rw [← hrel]
          exact beta_mem_L k' r'
        exact (neg_not_in_L (beta k r) (beta_mem_L k r) hL').elim
  · have hop := epsZPowMul_opposite_of_ne_zero hm hsign
    cases negative with
    | false =>
        change beta k' r' = epsZPowMul m (beta k r) at hrel
        rw [hrel] at hsign'
        exact (sameWindowSign_not_opposite hsign' hop).elim
    | true =>
        change beta k' r' = -(epsZPowMul m (beta k r)) at hrel
        have hneg := oppositeWindowSign_neg hop
        rw [hrel] at hsign'
        exact (sameWindowSign_not_opposite hsign' hneg).elim
end QseriesFormalization.Ch10
