-- Prove2me | solution 1 for QseriesFormalization.Ch10.conjAtom_weight_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:05:41.341212+00:00
-- url     : https://prove2.me/submissions/6ff4ac72-8dfc-45da-a110-3f8815024dab

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Theorems.hex_8b.hex_36.Thm_QseriesFormalization_Ch10_conjAtom_ACone_iff
import Theorems.hex_de.hex_22.Thm_QseriesFormalization_Ch10_conjAtom_DCone_iff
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



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (k t : Int) (h : InCones k (2 * t)) :
    BWeight k (2 * t) = BWeight t (2 * k) := by
  rcases h with hA | hD
  · have hA' := (conjAtom_ACone_iff k t).mp hA
    have hD : ¬ InDCone k (2 * t) := by
      intro hbad
      rcases hA with ⟨hk, ht⟩
      rcases hbad with ⟨hk', ht'⟩
      omega
    have hD' : ¬ InDCone t (2 * k) := by
      intro hbad
      rcases hA' with ⟨ht, hk⟩
      rcases hbad with ⟨ht', hk'⟩
      omega
    simp [BWeight, hA, hA']
  · have hD' := (conjAtom_DCone_iff k t).mp hD
    have hA : ¬ InACone k (2 * t) := by
      intro hbad
      rcases hD with ⟨hk, ht⟩
      rcases hbad with ⟨hk', ht'⟩
      omega
    have hA' : ¬ InACone t (2 * k) := by
      intro hbad
      rcases hD' with ⟨ht, hk⟩
      rcases hbad with ⟨ht', hk'⟩
      omega
    simp [BWeight, hA, hA', hD, hD']
end QseriesFormalization.Ch10
