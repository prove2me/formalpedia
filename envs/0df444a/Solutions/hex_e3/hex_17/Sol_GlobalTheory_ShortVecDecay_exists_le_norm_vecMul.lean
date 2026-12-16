-- Prove2me | solution 1 for GlobalTheory.ShortVecDecay.exists_le_norm_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:57:08.647575+00:00
-- url     : https://prove2.me/submissions/53696b01-f73a-4de4-bc05-fcffde102e00

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Theorems.hex_47.hex_3f.Thm_GlobalTheory_ShortVecDecay_exists_le_norm_pInf
import Theorems.hex_48.hex_53.Thm_GlobalTheory_ShortVecDecay_exists_norm_vecMul_le
import Theorems.hex_eb.hex_20.Thm_GlobalTheory_ShortVecDecay_exists_isCompact_vecMul
import Theorems.hex_64.hex_ff.Thm_GlobalTheory_ShortVecDecay_pFin_vecMul_diag
import Theorems.hex_e6.hex_32.Thm_GlobalTheory_ShortVecDecay_le_norm_vecMul_diag
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_99.hex_ed.Thm_GlobalTheory_OrbitTerm_FixesFirst_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped Pointwise
open GlobalTheory GlobalTheory.ShortVecDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.ShortVecDecay
theorem _root_.solution {ω κ : Set (GA E a)} (hω : IsCompact ω) (hκ : IsCompact κ) {L : Set (Fin a → Af E)}
    (hL : IsCompact L) : ∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ ω, ∀ k ∈ κ, ∀ (r : Fin a → ℝ) (hr : ∀ i, 0 < r i) (ρ : ℝ), 0 < ρ →
      (∀ i, ρ ≤ r i) → ∀ η : Fin a → E, η ≠ 0 → ∀ x : Fin a → Ad E,
        x = (fun j => algebraMap E (Ad E) (η j)) ᵥ* (b * (diagUnits a fun i => posIdele (K := E) (r i) (hr i)) * k).val →
        (fun i => pFin E (x i)) ∈ L → δ * ρ ≤ ‖fun i => pInf E (x i)‖ := by
  obtain ⟨M₁, hM₁, h₁⟩ := exists_norm_vecMul_le hκ.inv
  obtain ⟨M₂, hM₂, h₂⟩ := exists_norm_vecMul_le hω.inv
  obtain ⟨L₁, hL₁, g₁⟩ := exists_isCompact_vecMul hκ.inv hL
  obtain ⟨L₂, hL₂, g₂⟩ := exists_isCompact_vecMul hω.inv hL₁
  obtain ⟨ε, hε, hT⟩ := exists_le_norm_pInf (isCompact_iUnion fun i : Fin a => hL₂.image (continuous_apply i))
  refine ⟨ε / (M₁ * M₂), by positivity, fun b hb k hk r hr ρ hρ hρr η hη x hx hxL => ?_⟩
  set D := diagUnits a fun i => posIdele (K := E) (r i) (hr i) with hD
  set u₀ : Fin a → Ad E := fun j => algebraMap E (Ad E) (η j) with hu₀
  have e₂ : x ᵥ* (k⁻¹).val = (u₀ ᵥ* b.val) ᵥ* D.val := by
    rw [hx, vecMul_vecMul, vecMul_vecMul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]
  have e₀ : (u₀ ᵥ* b.val) ᵥ* (b⁻¹).val = u₀ := by
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  have f₂ := g₁ k⁻¹ (Set.inv_mem_inv.2 hk) x hxL
  rw [e₂, pFin_vecMul_diag] at f₂
  have f₀ := g₂ b⁻¹ (Set.inv_mem_inv.2 hb) _ f₂
  have n₂ := h₁ k⁻¹ (Set.inv_mem_inv.2 hk) x
  have n₀ := h₂ b⁻¹ (Set.inv_mem_inv.2 hb) (u₀ ᵥ* b.val)
  have n₁ := le_norm_vecMul_diag r hr hρ hρr (u₀ ᵥ* b.val)
  rw [e₀] at f₀ n₀
  rw [e₂] at n₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hη
  have n := (hT (η i) hi (Set.mem_iUnion.2 ⟨i, _, f₀, rfl⟩)).trans (norm_le_pi_norm (fun i => pInf E (u₀ i)) i)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc ε * ρ ≤ M₂ * ‖fun i => pInf E ((u₀ ᵥ* b.val) i)‖ * ρ := mul_le_mul_of_nonneg_right (n.trans n₀) hρ.le
    _ = M₂ * (ρ * ‖fun i => pInf E ((u₀ ᵥ* b.val) i)‖) := by ring
    _ ≤ M₂ * (M₁ * ‖fun i => pInf E (x i)‖) := mul_le_mul_of_nonneg_left (n₁.trans n₂) hM₂.le
    _ = _ := by ring
end GlobalTheory.ShortVecDecay
