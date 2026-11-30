-- Prove2me | solution 1 for QseriesFormalization.Ch10.epsZPowMul_opposite_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:10:49.394029+00:00
-- url     : https://prove2.me/submissions/ffa9f3f9-a39f-4b92-a849-d383a85bcbd9

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Theorems.hex_27.hex_b7.Thm_QseriesFormalization_Ch10_Tr_epsMul
import Theorems.hex_8b.hex_d6.Thm_QseriesFormalization_Ch10_windowComp_epsMul
import Theorems.hex_0d.hex_a2.Thm_QseriesFormalization_Ch10_Tr_epsInvMul
import Theorems.hex_aa.hex_86.Thm_QseriesFormalization_Ch10_windowComp_epsInvMul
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


section
namespace QseriesFormalization
namespace Ch10
private theorem forwardMixed_epsMul {x : PhiInt} (h : ForwardMixed x) :
    ForwardMixed (epsMul x) := by
  simp only [ForwardMixed] at h ⊢
  rw [Tr_epsMul, windowComp_epsMul]
  rcases h with h | h
  · left
    omega
  · right
    omega
private theorem backwardMixed_epsInvMul {x : PhiInt} (h : BackwardMixed x) :
    BackwardMixed (epsInvMul x) := by
  simp only [BackwardMixed] at h ⊢
  rw [Tr_epsInvMul, windowComp_epsInvMul]
  rcases h with h | h
  · left
    omega
  · right
    omega
private theorem first_forward_mixed {x : PhiInt} (h : SameWindowSign x) :
    ForwardMixed (epsMul x) := by
  simp only [SameWindowSign] at h
  simp only [ForwardMixed]
  rw [Tr_epsMul, windowComp_epsMul]
  rcases h with h | h
  · left
    omega
  · right
    omega
private theorem first_backward_mixed {x : PhiInt} (h : SameWindowSign x) :
    BackwardMixed (epsInvMul x) := by
  simp only [SameWindowSign] at h
  simp only [BackwardMixed]
  rw [Tr_epsInvMul, windowComp_epsInvMul]
  rcases h with h | h
  · left
    omega
  · right
    omega
private theorem epsNatMul_succ_mixed (n : Nat) {x : PhiInt}
    (h : SameWindowSign x) : ForwardMixed (epsNatMul (n + 1) x) := by
  induction n with
  | zero => simpa [epsNatMul] using first_forward_mixed h
  | succ n ih =>
      simpa [epsNatMul] using forwardMixed_epsMul ih
private theorem epsInvNatMul_succ_mixed (n : Nat) {x : PhiInt}
    (h : SameWindowSign x) : BackwardMixed (epsInvNatMul (n + 1) x) := by
  induction n with
  | zero => simpa [epsInvNatMul] using first_backward_mixed h
  | succ n ih =>
      simpa [epsInvNatMul] using backwardMixed_epsInvMul ih
private theorem forwardMixed_opposite {x : PhiInt} (h : ForwardMixed x) :
    OppositeWindowSign x := by
  simp only [ForwardMixed] at h
  simp only [OppositeWindowSign]
  rcases h with h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩
private theorem backwardMixed_opposite {x : PhiInt} (h : BackwardMixed x) :
    OppositeWindowSign x := by
  simp only [BackwardMixed] at h
  simp only [OppositeWindowSign]
  rcases h with h | h
  · exact Or.inr ⟨h.1, h.2.1⟩
  · exact Or.inl ⟨h.1, h.2.1⟩
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {m : Int} {x : PhiInt}
    (hm : m ≠ 0) (hx : SameWindowSign x) :
    OppositeWindowSign (epsZPowMul m x) := by
  cases m with
  | ofNat n =>
      cases n with
      | zero => exact (hm rfl).elim
      | succ n =>
          exact forwardMixed_opposite (epsNatMul_succ_mixed n hx)
  | negSucc n =>
      exact backwardMixed_opposite (epsInvNatMul_succ_mixed n hx)
end QseriesFormalization.Ch10
