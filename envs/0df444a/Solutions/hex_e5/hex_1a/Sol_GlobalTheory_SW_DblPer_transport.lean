-- Prove2me | solution 1 for GlobalTheory.SW.DblPer.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:02:58.426791+00:00
-- url     : https://prove2.me/submissions/6ddfa8a6-f112-41f8-a6f7-127dd843a060

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
namespace GlobalTheory.SW.DblPer
theorem _root_.solution {m : Type} [Fintype m] [DecidableEq m] (A B G D : Matrix m m ℂ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hG : G.det ≠ 0) (hD : Dᵀ = D)
    (h : D * (B * G⁻¹ * Aᵀ) = B * G⁻¹ * Aᵀ * D) :
    G * B⁻¹ * D * B = (A⁻¹ * D * A)ᵀ * G := by
  have hAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hA
  have hB' : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hG' : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hD, Matrix.transpose_nonsing_inv]

  set N := Aᵀ⁻¹ * G * B⁻¹ with hN
  have hMN : B * G⁻¹ * Aᵀ * N = 1 := by
    rw [hN]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hAt, Matrix.nonsing_inv_mul_cancel_left _ _ hG',
      Matrix.mul_nonsing_inv _ hB']
  have hNM : N * (B * G⁻¹ * Aᵀ) = 1 := by
    rw [hN]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hB', Matrix.mul_nonsing_inv_cancel_left _ _ hG',
      Matrix.nonsing_inv_mul _ hAt]
  have hND : N * D = D * N := by
    calc N * D = N * D * (B * G⁻¹ * Aᵀ * N) := by rw [hMN, Matrix.mul_one]
      _ = N * (D * (B * G⁻¹ * Aᵀ)) * N := by simp only [Matrix.mul_assoc]
      _ = N * (B * G⁻¹ * Aᵀ * D) * N := by rw [h]
      _ = (N * (B * G⁻¹ * Aᵀ)) * D * N := by simp only [Matrix.mul_assoc]
      _ = D * N := by rw [hNM, Matrix.one_mul]
  have hAN : Aᵀ * N = G * B⁻¹ := by
    rw [hN]; simp only [Matrix.mul_assoc]; rw [Matrix.mul_nonsing_inv_cancel_left _ _ hAt]
  calc G * B⁻¹ * D * B = Aᵀ * N * D * B := by rw [hAN]
    _ = Aᵀ * (N * D) * B := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * (D * N) * B := by rw [hND]
    _ = Aᵀ * D * Aᵀ⁻¹ * G * (B⁻¹ * B) := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = Aᵀ * (D * Aᵀ⁻¹) * G := by
      rw [Matrix.nonsing_inv_mul _ hB', Matrix.mul_one]; simp only [Matrix.mul_assoc]
end GlobalTheory.SW.DblPer
