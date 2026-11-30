-- Prove2me | solution 1 for GlobalTheory.Dict.ThetaHalf.mem_smul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:55:09.439434+00:00
-- url     : https://prove2.me/submissions/0e0b7fcb-e17b-4cee-91f7-0653144fd126

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFunctionNeZeroAtDivisionPointSelfDualStatement
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelOneThetaNeZeroOnIdealHalfLattice
import Theorems.hex_26.hex_46.Thm_GlobalTheory_Dict_ThetaHalf_EF_inv_smul
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_58.hex_18.Thm_GlobalTheory_SW_TensLat_EF_smul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict
open GlobalTheory.SW hiding Level
open scoped ComplexConjugate Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThetaHalf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.Dict.ThetaHalf
theorem _root_.solution (X : Data E r) {L : Lt E r} (hL : SelfD X L) {𝔪 : Ideal (𝓞 E)} {M : ℕ}
    (hM : M ≠ 0) (h𝔪 : 𝔪 * conjI 𝔪 = Ideal.span {(M : 𝓞 E)}) (x : Fin r → E) :
    x ∈ 𝔪 • L ↔ ∀ y ∈ 𝔪 • L, ∃ k : ℤ, (M : ℚ)⁻¹ * EF X x y = k := by
  have hME : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hcc : ∀ a : E, cc (cc a) = a := fun a => IsCMField.complexConj_apply_apply E a
  constructor
  · intro hx y hy
    refine Submodule.smul_induction_on hx (fun a ha u hu => ?_) fun x₁ x₂ h₁ h₂ => ?_
    · refine Submodule.smul_induction_on hy (fun b hb v hv => ?_) fun y₁ y₂ h₁ h₂ => ?_
      · let b' : 𝓞 E := ⟨cc (b : E), Base.isIntegral_cc b.isIntegral_coe⟩
        have hb' : b' ∈ conjI 𝔪 := Ideal.subset_span ⟨b, hb, rfl⟩
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (h𝔪 ▸ Ideal.mul_mem_mul ha hb')
        have ht' : (t : E) * M = a * cc (b : E) := by
          have h5 := congrArg (algebraMap (𝓞 E) E) ht
          rw [map_mul, map_mul, map_natCast] at h5
          exact h5
        obtain ⟨k, hk⟩ := (hL.2 _).1 (L.smul_mem t hu) v hv
        refine ⟨k, ?_⟩
        rw [← hk, ← EF_inv_smul]
        change EF X ((M : E)⁻¹ • (a : E) • u) ((b : E) • v) = EF X ((t : E) • u) v
        rw [← hcc (b : E), ← TensLat.EF_smul, smul_smul, smul_smul]
        congr 2
        field_simp
        linear_combination -ht'
      · obtain ⟨k₁, h₁⟩ := h₁
        obtain ⟨k₂, h₂⟩ := h₂
        refine ⟨k₁ + k₂, ?_⟩
        rw [Int.cast_add, ← h₁, ← h₂]
        simp only [TensLat.EF_eq_bilin, map_add, mul_add]
    · obtain ⟨k₁, h₁⟩ := h₁
      obtain ⟨k₂, h₂⟩ := h₂
      refine ⟨k₁ + k₂, ?_⟩
      rw [Int.cast_add, ← h₁, ← h₂]
      simp only [TensLat.EF_eq_bilin, map_add, mul_add, LinearMap.add_apply]
  · intro h
    have h1 : ∀ b ∈ conjI 𝔪, b • (M : E)⁻¹ • x ∈ L := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨a, ha, hb⟩ := hb
        refine (hL.2 _).2 fun u hu => ?_
        obtain ⟨k, hk⟩ := h _ (Submodule.smul_mem_smul ha hu)
        refine ⟨k, ?_⟩
        change EF X ((b : E) • (M : E)⁻¹ • x) u = k
        rw [hb, TensLat.EF_smul, hcc, EF_inv_smul]
        exact hk
      | zero => simp
      | add a b _ _ ha hb => rw [add_smul]; exact L.add_mem ha hb
      | smul t a _ ha => rw [smul_eq_mul, mul_smul]; exact L.smul_mem t ha
    have h2 : ∀ c ∈ 𝔪 * conjI 𝔪, c • (M : E)⁻¹ • x ∈ 𝔪 • L := by
      intro c hc
      refine Submodule.mul_induction_on hc (fun a ha b hb => ?_) fun c₁ c₂ h₁ h₂ => ?_
      · rw [mul_smul]; exact Submodule.smul_mem_smul ha (h1 b hb)
      · rw [add_smul]; exact add_mem h₁ h₂
    have h3 := h2 M (h𝔪 ▸ Ideal.mem_span_singleton_self _)
    have h4 : (M : 𝓞 E) • (M : E)⁻¹ • x = x := by
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul E, smul_smul, mul_inv_cancel₀ hME,
        one_smul]
    rwa [h4] at h3
end GlobalTheory.Dict.ThetaHalf
