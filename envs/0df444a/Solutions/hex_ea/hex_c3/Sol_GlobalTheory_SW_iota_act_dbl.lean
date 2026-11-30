-- Prove2me | solution 1 for GlobalTheory.SW.iota_act_dbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:20.667547+00:00
-- url     : https://prove2.me/submissions/015ab2a0-e5a9-47bf-b611-3c9effaae868

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Theorems.hex_96.hex_38.Thm_GlobalTheory_SW_DblPair_gauss
import Theorems.hex_92.hex_f8.Thm_GlobalTheory_SW_DblPair_iota_mem
import Theorems.hex_5b.hex_eb.Thm_GlobalTheory_SW_DblPair_place
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_SW_DblPair_inv_swap
import Theorems.hex_91.hex_e9.Thm_GlobalTheory_SW_DblPair_det_swap
import Theorems.hex_d4.hex_dc.Thm_GlobalTheory_SW_DblPair_of_at
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_SW_DblPair_det_factor
import Theorems.hex_b5.hex_b2.Thm_GlobalTheory_SW_DblPair_exp_factor
import Theorems.hex_94.hex_9a.Thm_GlobalTheory_SW_HAct_blocks
import Theorems.hex_5b.hex_7a.Thm_GlobalTheory_SW_HAct_map_blocks
import Theorems.hex_17.hex_72.Thm_GlobalTheory_SW_HAct_map_ccT
import Theorems.hex_5b.hex_1c.Thm_GlobalTheory_SW_HAct_map_mem
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_SW_unitary_act_halfSpace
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory.SW.DblPair
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ γ₁ γ₂ : GL (Fin r) E, IsUn X γ₁ → IsUn X γ₂ → iota X γ₁ γ₂ ∈ UU E r ∧ ∃ a : ℂ, a ≠ 0 ∧ ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, hAct X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) = dblZ X (lact γ₁ x₁) (lact γ₂ x₂) ∧ ∀ z₁ w : Fin n → Fin g → ℂ, (dblz X idx (lact γ₁ x₁) (lact γ₂ x₂) z₁ w = fun τ => Matrix.of fun k => (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ *ᵥ dblz X idx x₁ x₂ z₁ w τ k) ∧ (dblz' X idx (lact γ₁ x₁) (lact γ₂ x₂) z₁ w = fun τ => Matrix.of fun k => dblz' X idx x₁ x₂ z₁ w τ k ᵥ* (hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹) ∧ kZero X idx (lact γ₁ x₁) (lact γ₂ x₂) z₁ w * hFac X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) (dblz X idx x₁ x₂ z₁ w) (dblz' X idx x₁ x₂ z₁ w) = a * kZero X idx x₁ x₂ z₁ w := by
  intro E _ _ _ r X g bas idx n _ hn γ₁ γ₂ h₁ h₂
  have hι := iota_mem X h₁ h₂
  obtain ⟨⟨g1, -, g3, -⟩, hact⟩ := unitary_act_halfSpace E X.Ψ r _ hι
  refine ⟨hι, ∏ τ : X.Ψ, τ.1 (iota X γ₁ γ₂).det ^ (n / 2), ?_, fun x₁ hx₁ x₂ hx₂ => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ ((map_ne_zero _).2 g1.ne_zero)
  obtain ⟨-, hZ, hd⟩ := GlobalTheory.SW.dblZ_mem_Hn E r X x₁ hx₁ x₂ hx₂
  have hq := (hact _ hZ).1
  choose M M' m1 m2 m3 m4 m5 using fun τ => place X h₁ h₂ hx₁ hx₂ τ (hd τ).1 (hd τ).2.1
  have hG : ∀ τ : X.Ψ, (X.Gm.map τ.1).det ≠ 0 := fun τ => by
    have : (X.Gm.map τ.1).det = τ.1 X.Gm.det := (RingHom.map_det τ.1 X.Gm).symm
    rw [this]
    exact (map_ne_zero _).2 X.Gm_det
  have hQ' : ∀ τ, (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ).det ≠ 0 := fun τ h =>
    (hq τ).1 (by rw [← (hq τ).2.1, h, zero_mul])
  have dM : ∀ τ, (M τ).det = (hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ).det := fun τ => by
    rw [det_swap (m3 τ) (hG τ), det_transpose]
  have dM' : ∀ τ, (M' τ).det = (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ).det := fun τ =>
    det_swap (m4 τ).symm (hG τ)
  have i1 : ∀ τ, X.Gm.map τ.1 * (hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ =
      (M τ)⁻¹ᵀ * X.Gm.map τ.1 := fun τ => by
    rw [inv_swap (m3 τ) (hq τ).1 (by rw [det_transpose, dM]; exact (hq τ).1),
      transpose_nonsing_inv]
  have i2 : ∀ τ, X.Gm.map τ.1 * (M' τ)⁻¹ =
      (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ * X.Gm.map τ.1 := fun τ =>
    inv_swap (m4 τ).symm (by rw [dM']; exact hQ' τ) (hQ' τ)
  have hA : hAct X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) = dblZ X (lact γ₁ x₁) (lact γ₂ x₂) := by
    funext τ
    rw [hAct, m5, Matrix.smul_mul, Matrix.mul_assoc, i1]
    simp only [dblZ, m1, Matrix.mul_inv_rev, transpose_mul, Matrix.mul_assoc]
  refine ⟨hA, fun z₁ w => ?_⟩
  have hz : dblz X idx (lact γ₁ x₁) (lact γ₂ x₂) z₁ w = fun τ => Matrix.of fun k =>
      (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ *ᵥ dblz X idx x₁ x₂ z₁ w τ k := by
    funext τ k
    simp only [dblz, of_at, m2, Matrix.mul_inv_rev, mulVec_smul, mulVec_mulVec,
      ← Matrix.mul_assoc, i2]
  have hz' : dblz' X idx (lact γ₁ x₁) (lact γ₂ x₂) z₁ w = fun τ => Matrix.of fun k =>
      dblz' X idx x₁ x₂ z₁ w τ k ᵥ* (hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ := by
    funext τ k
    simp only [dblz', of_at, m1, Matrix.mul_inv_rev, smul_vecMul, vecMul_vecMul, i1]
    rw [← mulVec_mulVec, ← vecMul_vecMul, vecMul_transpose]
  refine ⟨hz, hz', ?_⟩
  have hb := fun τ : X.Ψ => HAct.map_mem τ.1 g3
  rw [kZero, kZero, hFac, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, hz, hz', ← hA]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hcd : (iota X γ₁ γ₂).toBlocks₂₁.map τ.1 * ((iota X γ₁ γ₂).toBlocks₂₂.map τ.1)ᴴ =
      (iota X γ₁ γ₂).toBlocks₂₂.map τ.1 * ((iota X γ₁ γ₂).toBlocks₂₁.map τ.1)ᴴ := by
    have h := hb τ
    rw [HAct.map_ccT, HAct.map_blocks, fromBlocks_conjTranspose] at h
    simpa only [conjTranspose_conjTranspose] using (HAct.blocks h).2.2.2
  have hga : (hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ *
      (imH (hAct X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ))⁻¹ *
      (hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ +
      (2 * I) • ((hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ)⁻¹ *
        (iota X γ₁ γ₂).toBlocks₂₁.map τ.1) = (imH (dblZ X x₁ x₂ τ))⁻¹ :=
    gauss hcd (hq τ).1 (hQ' τ) (hZ τ).det_pos.ne' (hq τ).2.2.2
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m) / 2 = m := by omega
  refine exp_factor ?_ ?_
  · rw [m1, m2, det_mul, det_mul, dM, dM', hm, ← (hq τ).2.1]
    exact det_factor (hd τ).1 (hd τ).2.1 (hQ' τ) ((map_ne_zero _).2 g1.ne_zero) m
  · rw [← hga]
    simp only [of_at, add_mulVec, dotProduct_add, Finset.sum_add_distrib, smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← Finset.mul_sum, ← dotProduct_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
    ring
end GlobalTheory.SW
