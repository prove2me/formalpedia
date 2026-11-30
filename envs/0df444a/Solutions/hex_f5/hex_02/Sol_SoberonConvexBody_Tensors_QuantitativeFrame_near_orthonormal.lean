-- Prove2me | solution 1 for SoberonConvexBody.Tensors.QuantitativeFrame.near_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:04.501445+00:00
-- url     : https://prove2.me/submissions/dd018bd1-ac8a-4981-955c-0d1f563482af

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Theorems.hex_21.hex_ef.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_normalize_near_unit
import Theorems.hex_ea.hex_c9.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_inner_normalize_zero
import Theorems.hex_1b.hex_c5.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_abs_inner_of_near
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
namespace SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (delta : Real) (hd : 0 ≤ delta) (hsmall : delta < 1/100)
    (n : Fin 4 -> E4) (hn : forall i, norm (n i) = 1)
    (hp : forall i j, i ≠ j -> |inner Real (n i) (n j)| ≤ delta) :
    ∃ q : Fin 4 -> E4, IsONFrame q ∧ forall i, norm (n i - q i) ≤ 26*delta := by
  let q0 := n 0
  have hn0 : norm q0 = 1 := hn 0
  have h00 : inner Real q0 q0 = 1 := by rw [real_inner_self_eq_norm_sq, hn0]; norm_num
  let b10 := inner Real (n 1) q0
  let v1 := n 1 - b10 • q0
  let q1 := normalize v1
  have hb10 : |b10| ≤ delta := hp 1 0 (by decide)
  have hv1 : norm (v1 - n 1) ≤ delta := by
    have he : v1 - n 1 = -(b10 • q0) := by dsimp [v1]; abel
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, hn0, mul_one]
    exact hb10
  obtain ⟨hn1, hc1⟩ := normalize_near_unit v1 (n 1) delta (hn 1) hv1 (by linarith)
  change norm q1 = 1 at hn1
  change norm (q1-n 1) ≤ 2*delta at hc1
  have h10 : inner Real q1 q0 = 0 := by
    apply inner_normalize_zero
    simp [v1, b10, inner_sub_left, real_inner_smul_left, hn0]
  have h01 : inner Real q0 q1 = 0 := by rw [real_inner_comm, h10]
  have h11 : inner Real q1 q1 = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num

  let b20 := inner Real (n 2) q0
  let b21 := inner Real (n 2) q1
  let v2 := n 2 - b20 • q0 - b21 • q1
  let q2 := normalize v2
  have hb20 : |b20| ≤ delta := hp 2 0 (by decide)
  have hb21 : |b21| ≤ 3*delta := by
    have h := abs_inner_of_near (n 2) (n 1) q1 delta (2*delta)
      (hn 2) (hp 2 1 (by decide)) hc1
    change |b21| ≤ _ at h
    linarith
  have hv2 : norm (v2-n 2) ≤ 4*delta := by
    have he : v2-n 2 = -(b20 • q0 + b21 • q1) := by dsimp [v2]; abel
    rw [he, norm_neg]
    calc
      norm (b20 • q0 + b21 • q1) ≤ norm (b20 • q0) + norm (b21 • q1) := norm_add_le _ _
      _ = |b20| + |b21| := by simp [norm_smul, Real.norm_eq_abs, hn0, hn1]
      _ ≤ 4*delta := by linarith
  obtain ⟨hn2, hc2⟩ := normalize_near_unit v2 (n 2) (4*delta) (hn 2) hv2 (by linarith)
  change norm q2 = 1 at hn2
  have hc2' : norm (q2-n 2) ≤ 8*delta := by change norm (q2-n 2) ≤ _ at hc2; linarith
  have h20 : inner Real q2 q0 = 0 := by
    apply inner_normalize_zero
    simp [v2, b20, inner_sub_left, real_inner_smul_left, h10, hn0]
  have h02 : inner Real q0 q2 = 0 := by rw [real_inner_comm, h20]
  have h21 : inner Real q2 q1 = 0 := by
    apply inner_normalize_zero
    simp [v2, b21, inner_sub_left, real_inner_smul_left, h01, hn1]
  have h12 : inner Real q1 q2 = 0 := by rw [real_inner_comm, h21]
  have h22 : inner Real q2 q2 = 1 := by rw [real_inner_self_eq_norm_sq, hn2]; norm_num

  let b30 := inner Real (n 3) q0
  let b31 := inner Real (n 3) q1
  let b32 := inner Real (n 3) q2
  let v3 := n 3 - b30 • q0 - b31 • q1 - b32 • q2
  let q3 := normalize v3
  have hb30 : |b30| ≤ delta := hp 3 0 (by decide)
  have hb31 : |b31| ≤ 3*delta := by
    have h := abs_inner_of_near (n 3) (n 1) q1 delta (2*delta)
      (hn 3) (hp 3 1 (by decide)) hc1
    change |b31| ≤ _ at h
    linarith
  have hb32 : |b32| ≤ 9*delta := by
    have h := abs_inner_of_near (n 3) (n 2) q2 delta (8*delta)
      (hn 3) (hp 3 2 (by decide)) hc2'
    change |b32| ≤ _ at h
    linarith
  have hv3 : norm (v3-n 3) ≤ 13*delta := by
    have he : v3-n 3 = -(b30 • q0 + b31 • q1 + b32 • q2) := by dsimp [v3]; abel
    rw [he, norm_neg]
    calc
      norm (b30 • q0 + b31 • q1 + b32 • q2)
          ≤ norm (b30 • q0 + b31 • q1) + norm (b32 • q2) := norm_add_le _ _
      _ ≤ norm (b30 • q0) + norm (b31 • q1) + norm (b32 • q2) := by
        have := norm_add_le (b30 • q0) (b31 • q1)
        linarith
      _ = |b30| + |b31| + |b32| := by simp [norm_smul, Real.norm_eq_abs, hn0, hn1, hn2]
      _ ≤ 13*delta := by linarith
  obtain ⟨hn3, hc3⟩ := normalize_near_unit v3 (n 3) (13*delta) (hn 3) hv3 (by linarith)
  change norm q3 = 1 at hn3
  have hc3' : norm (q3-n 3) ≤ 26*delta := by change norm (q3-n 3) ≤ _ at hc3; linarith
  have h30 : inner Real q3 q0 = 0 := by
    apply inner_normalize_zero
    simp [v3, b30, inner_sub_left, real_inner_smul_left, h10, h20, hn0]
  have h03 : inner Real q0 q3 = 0 := by rw [real_inner_comm, h30]
  have h31 : inner Real q3 q1 = 0 := by
    apply inner_normalize_zero
    simp [v3, b31, inner_sub_left, real_inner_smul_left, h01, h21, hn1]
  have h13 : inner Real q1 q3 = 0 := by rw [real_inner_comm, h31]
  have h32 : inner Real q3 q2 = 0 := by
    apply inner_normalize_zero
    simp [v3, b32, inner_sub_left, real_inner_smul_left, h02, h12, hn2]
  have h23 : inner Real q2 q3 = 0 := by rw [real_inner_comm, h32]
  have h33 : inner Real q3 q3 = 1 := by rw [real_inner_self_eq_norm_sq, hn3]; norm_num
  let q : Fin 4 -> E4 := ![q0,q1,q2,q3]
  refine ⟨q, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [q, q0, q1, q2, q3, hn0, hn1, hn2, hn3,
        h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h30, h31, h32, h33]
  · intro i
    fin_cases i
    · simp [q, q0]
      linarith [hd]
    · change norm (n 1 - q1) ≤ 26 * delta
      rw [norm_sub_rev]
      linarith [hc1]
    · change norm (n 2 - q2) ≤ 26 * delta
      rw [norm_sub_rev]
      linarith [hc2']
    · change norm (n 3 - q3) ≤ 26 * delta
      rw [norm_sub_rev]
      linarith [hc3']
end SoberonConvexBody.Tensors.QuantitativeFrame
