-- Prove2me | solution 1 for GlobalTheory.DblHeightInt.integrable_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:23.280805+00:00
-- url     : https://prove2.me/submissions/65aa49a8-3d46-4853-b6c0-37c3539e701d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_2a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightConvReal
import Definitions.hex_39.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionLocalStatement
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductIntegerStatement
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBoundStatement
import Definitions.hex_9a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizersStatement
import Definitions.hex_e4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingStabilizers
import Theorems.hex_b6.hex_a5.Thm_GlobalTheory_DblHeightInt_integrable_left
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_76.hex_2e.Thm_GlobalTheory_AdelicPointsUnimod_isMulRightInvariant_adelic
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_ea.hex_3f.Thm_GlobalTheory_Doubling_HasIwasawa_hgtH_left
import Theorems.hex_a6.hex_8b.Thm_GlobalTheory_Doubling_aH_ioDiag
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_Doubling_absE_conjUnit
import Theorems.hex_46.hex_8e.Thm_GlobalTheory_Doubling_coe_ioDiag
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_4e.hex_a1.Thm_GlobalTheory_HermUnimod_exists_anti
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DblHeightInt
open scoped ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DblHeightInt
theorem _root_.solution (hcm : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J)
    {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} (hQ : Q = dblGram finSumFinEquiv J)
    (L : Submodule (𝓞 E) (Fin n → E)) [Submodule.IsLattice E L] {a : GL (Fin n) (AF F ⊗[F] E)}
    (ha : IsMajorantFrame σ J a) (hI : HasIwasawa σ Q (KAd σ Q L a)) (μ : Measure (GAd σ J)) (hμ : μ.IsHaarMeasure) :
    ∃ R : ℝ, ∀ t : ℝ, R < t → Integrable (fun g => (hgtAd σ Q L a (ioH (AF F) σ hQ (1, g)) : ℝ) ^ t) μ := by
  obtain ⟨R, hR⟩ := integrable_left hcm hJ hQ L ha hI
  obtain ⟨δ, hδ, hσδ⟩ := GlobalTheory.HermUnimod.exists_anti hcm
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := t2Space_adeleRing' (F := F)
  haveI := GlobalTheory.AdelicPointsUnimod.isMulRightInvariant_adelic σ (GlobalTheory.SiegelSet.sigma_sigma hcm) hδ hσδ hJ μ
  have hH : μ.inv.IsHaarMeasure := {}
  refine ⟨R, fun t ht => ?_⟩
  have := (integrable_map_equiv (μ := μ) (MeasurableEquiv.inv (GAd σ J)) _).1 (hR μ.inv hH t ht)
  refine this.congr (Eventually.of_forall fun g => ?_)
  have e : ioH (AF F) σ hQ (1, g) = (ioDiag hQ g : GAd σ Q) * ioH (AF F) σ hQ (g⁻¹, 1) := by
    rw [coe_ioDiag, ← map_mul, Prod.mk_mul_mk, mul_inv_cancel, mul_one]
  have e2 := hI.hgtH_left continuous_absE (isCompact_KAd hcm) (ioDiag hQ g) (ioH (AF F) σ hQ (g⁻¹, 1))
  rw [aH_ioDiag, abs_detH (absE_conjUnit σ) hJ.2, one_mul, ← e] at e2
  exact congrArg (fun x : ℝ≥0 => (x : ℝ) ^ t) e2.symm
end GlobalTheory.DblHeightInt
