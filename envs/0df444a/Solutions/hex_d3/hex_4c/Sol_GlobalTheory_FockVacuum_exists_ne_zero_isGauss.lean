-- Prove2me | solution 1 for GlobalTheory.FockVacuum.exists_ne_zero_isGauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:29.142872+00:00
-- url     : https://prove2.me/submissions/2e505caa-c991-4261-969d-ee70bf92aaaa

import Mathlib
import Definitions.hex_b9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesInsertZero
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_88.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExistsStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_b8.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroGaussianVector
import Theorems.hex_64.hex_ed.Thm_GlobalTheory_FockVacuum_tprod_one_ne_zero
import Theorems.hex_34.hex_eb.Thm_GlobalTheory_FockVacuum_actsD_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_21.hex_7e.Thm_GlobalTheory_T_cartanEigen_orthonormalFrame_exists
import Theorems.hex_ac.hex_9d.Thm_GlobalTheory_T_fockPolynomialSpace_eq_fockImage_of_arch_laws
import Theorems.hex_1f.hex_6f.Thm_GlobalTheory_T_fockToSchrodingerMapExists_of_archHeisenbergDerivatives
import Theorems.hex_13.hex_9a.Thm_GlobalTheory_T_schwartzFockVacuumLineUnique_of_heisenberg_derivatives
import Theorems.hex_d9.hex_df.Thm_GlobalTheory_ThK_PlaneEv_incM_map_piInf_emb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open GlobalTheory GlobalTheory.FockVacuum
namespace GlobalTheory.FockVacuum
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d r s r' s' : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W), B.IsGood σ → X.IsHerm σ B r s →
    W.IsSkew σ B r' s' → GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.ActsLaws →
    ∃ f₀ : SInf F (Fin n × Fin d), f₀ ≠ 0 ∧ M.IsGauss B.ψ B.emb f₀ := by
  intro F E _ _ _ _ _ σ B n d r s r' s' X W M hB hX hW hD hL
  choose A hA hAθ using fun w => GlobalTheory.T.cartanEigen_orthonormalFrame_exists _ _ _ _ _ (hX.sig w) (hX.cartan w)
  choose C hC hCθ using fun w => GlobalTheory.T.cartanEigen_orthonormalFrame_exists _ _ _ _ _ (hW.sig w) (hW.cartan w)
  have fr : GlobalTheory.RealLift.Framed B.emb (incM F X.J) (incM F W.J) 1 Complex.I A C := by
    refine ⟨one_mul _, fun w => ?_, fun w => ?_⟩
    · rw [incM_map_piInf_emb, one_smul]; exact hA w
    · rw [incM_map_piInf_emb]; exact hC w
  obtain ⟨Φ, hΦ⟩ := GlobalTheory.T.fockToSchrodingerMapExists_of_archHeisenbergDerivatives hD F E σ _ _ _ _ _ _ _ B.ψ B.emb _ _ M.co 1 Complex.I A C hB.cm hB.std fr
  have hr := GlobalTheory.T.fockPolynomialSpace_eq_fockImage_of_arch_laws hL hD (GlobalTheory.T.schwartzFockVacuumLineUnique_of_heisenberg_derivatives hD) F E σ n d _ _ _ _ X W M B.ψ B.emb A C Φ hB.cm hB.std fr hAθ hCθ hΦ
  by_contra hno
  push_neg at hno
  have hbot : M.Pol B.ψ B.emb = ⊥ := by
    refine eq_bot_iff.2 (sInf_le ⟨fun f₀ hf₀ => ?_, fun u _ f hf f₁ hf₁ => ?_⟩)
    · rw [Submodule.mem_bot]
      by_contra h
      exact hno f₀ h hf₀
    · rw [Submodule.mem_bot] at hf ⊢
      subst hf
      exact (hL F _ 0 f₁ 0).2.2.1 _ hf₁ (actsD_zero M B.ψ u)
  have hmem : Φ (PiTensorProduct.tprod ℂ fun _ => 1) ∈ M.Pol B.ψ B.emb := hr ▸ LinearMap.mem_range_self Φ _
  rw [hbot, Submodule.mem_bot] at hmem
  exact tprod_one_ne_zero _ _ _ _ _ (hΦ.1 (hmem.trans (map_zero Φ).symm))
end GlobalTheory.FockVacuum
