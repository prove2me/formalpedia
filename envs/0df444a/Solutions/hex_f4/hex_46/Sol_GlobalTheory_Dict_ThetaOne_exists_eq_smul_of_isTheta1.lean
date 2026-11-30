-- Prove2me | solution 1 for GlobalTheory.Dict.ThetaOne.exists_eq_smul_of_isTheta1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:40.757141+00:00
-- url     : https://prove2.me/submissions/2fa539e8-a4bb-446d-b5a5-906f030ac5fe

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_Dict_ThetaOne_proportional_of_selfDual
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_Dict_hx_eq_hermForm
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_c4.hex_15.Thm_GlobalTheory_Dict_span_image_pv
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_SW_TensLat_EF_eq_bilin
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_SiegelNormalForm_form_single
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThetaOne
namespace GlobalTheory.Dict.ThetaOne
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ L : Lt E r, SelfD X L → ∀ x ∈ X.dom, ∀ θ θ' : (Fin g → ℂ) → ℂ, IsTheta1 X bas idx w x L θ → IsTheta1 X bas idx w x L θ' → θ' ≠ 0 → ∃ a : ℂ, θ = a • θ' := by
  intro E _ _ _ r X g bas idx n hs hn w hw hw1 L hL x hxd θ θ' h1 h2 h0
  classical
  obtain ⟨hsymm, hposx, him, -, -, hinj, -, -⟩ := hx_laws E r X g bas idx n hs hn x hxd
  have hspE := TensLat.span_of_selfD X hL
  obtain ⟨hLfg, hLd⟩ := hL
  set Hm := ThFr.Hm X bas idx x with hHm
  have hform : ∀ z z', hx X bas idx x z z' = z ⬝ᵥ Hm.mulVec (star z') := fun z z' => by
    rw [hx_eq_hermForm idx x z z']; rfl
  have hH : Hm.IsHermitian := Matrix.IsHermitian.ext fun i j => by
    have h := hsymm (Pi.single j 1) (Pi.single i 1)
    rw [hform, hform, SiegelNormalForm.form_single, SiegelNormalForm.form_single] at h
    rw [h]; rfl
  have hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re := fun z hz => by
    rw [← hform]; exact hposx z hz
  obtain ⟨B, hBE⟩ : ∃ B : LinearMap.BilinForm ℚ (Fin r → E), ∀ u v, EF X u v = B u v :=
    ⟨_, TensLat.EF_eq_bilin X⟩
  have hadd : ∀ u v, pv X idx x (u + v) = pv X idx x u + pv X idx x v := by
    intro u v; funext j
    simp only [pv, per, Function.comp_apply, Pi.add_apply]
    split_ifs
    · simp only [Data.emb, hermC]
      simp [map_add, Finset.sum_add_distrib, mul_add, add_mul, dotProduct_add]
    · first | unfold Data.emb | skip
      simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  let p : (Fin r → E) →ₗ[ℤ] (Fin g → ℂ) := (AddMonoidHom.mk' (pv X idx x) hadd).toIntLinearMap
  have hp : ∀ v, p v = pv X idx x v := fun v => rfl
  have hfg' : (L.restrictScalars ℤ).FG := hLfg.restrictScalars
  have hL' : ∀ y, y ∈ L.restrictScalars ℤ ↔ ∀ z ∈ L.restrictScalars ℤ, ∃ k : ℤ, B y z = k := by
    intro y; simpa [hBE] using hLd y
  have hsp : Submodule.span ℝ (p '' ((L.restrictScalars ℤ : Submodule ℤ (Fin r → E)) : Set (Fin r → E))) = ⊤ :=
    span_image_pv idx hs hxd L hspE
  have hB : ∀ u v, (p u ⬝ᵥ Hm.mulVec (star (p v))).im = (B u v : ℝ) := fun u v => by
    rw [hp, hp, ← hform, him, hBE]
  let c : (Fin r → E) → ℂ := fun v => cexp (-(Real.pi * I * ((EF X v (w • v) : ℚ) : ℂ)))
  have hc : ∀ v, ‖c v‖ = 1 := fun v => by
    simp [c, Complex.norm_exp]
  have hlaw : ∀ ϑ : (Fin g → ℂ) → ℂ, IsTheta1 X bas idx w x L ϑ → ∀ v ∈ L.restrictScalars ℤ, ∀ z,
      ϑ (z + p v) = (c v * cexp (Real.pi * (z ⬝ᵥ Hm.mulVec (star (p v))) +
        Real.pi / 2 * (p v ⬝ᵥ Hm.mulVec (star (p v))))) * ϑ z := by
    intro ϑ hϑ v hv z
    have h := congrFun (hϑ.2 v hv) z
    simp only [fock, eps1, Pi.smul_apply, smul_eq_mul] at h
    rw [hform, add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    rw [hp, ← h, ← _root_.mul_assoc, ← _root_.mul_assoc]
    simp only [c]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hS : ∀ s : ℂ, s = 0 → ϑ (z + pv X idx x v) = cexp s * ϑ (z + pv X idx x v) := by
      intro s hs0; rw [hs0, Complex.exp_zero, _root_.one_mul]
    apply hS
    push_cast
    ring
  have hnot := proportional_of_selfDual B p hinj (L.restrictScalars ℤ) hfg' hL' hsp hH hpos hB c hc
    ![θ, θ'] (fun k => by fin_cases k <;> simp [h1.1, h2.1])
    (fun k => by
      fin_cases k
      · exact hlaw θ h1
      · exact hlaw θ' h2)
  rw [LinearIndependent.pair_iff] at hnot
  push_neg at hnot
  obtain ⟨s, t, hst, hne⟩ := hnot
  by_cases hs0 : s = 0
  · subst hs0
    have ht : t ≠ 0 := hne rfl
    simp only [zero_smul, zero_add, smul_eq_zero, ht, false_or] at hst
    exact absurd hst h0
  · refine ⟨-t / s, ?_⟩
    funext z
    have hz := congrFun hst z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination hz
end GlobalTheory.Dict.ThetaOne
