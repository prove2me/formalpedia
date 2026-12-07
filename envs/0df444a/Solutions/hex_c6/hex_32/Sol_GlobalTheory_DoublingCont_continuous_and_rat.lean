-- Prove2me | solution 1 for GlobalTheory.DoublingCont.continuous_and_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:45.132852+00:00
-- url     : https://prove2.me/submissions/0166cc5f-89c3-4979-9954-a8760e1a0866

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_04.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingContinuousRational
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.DoublingCont
namespace GlobalTheory.DoublingCont
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (J : Matrix (Fin d) (Fin d) E) (J₂ : Matrix (Fin (d + d)) (Fin (d + d)) E),
    ∀ i : UA σ J × UA σ J →* UA σ J₂, (∀ h h', mat (i (h, h')) = blkMat finSumFinEquiv (mat h) (mat h')) →
      Continuous i ∧ ∀ δ ∈ ratU σ J, i (1, δ) ∈ ratU σ J₂ := by
  intro F E _ _ _ _ _ σ d J J₂ i hi
  refine ⟨?_, ?_⟩
  ·
    have hb : Continuous fun p : Matrix (Fin d) (Fin d) (AE F E) × Matrix (Fin d) (Fin d) (AE F E) =>
        blkMat finSumFinEquiv p.1 p.2 :=
      (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_submatrix _ _
    have hv : Continuous fun g : UA σ J => ((g.1 : GL (Fin d) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E)) :=
      Units.continuous_val.comp continuous_subtype_val
    have hw : Continuous fun g : UA σ J => (((g.1 : GL (Fin d) (AE F E))⁻¹ : GL (Fin d) (AE F E)) :
        Matrix (Fin d) (Fin d) (AE F E)) :=
      Units.continuous_coe_inv.comp continuous_subtype_val
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · have : (fun x : UA σ J × UA σ J => (((i x).1 : GL (Fin (d + d)) (AE F E)) : Matrix (Fin (d + d)) (Fin (d + d)) (AE F E))) =
          fun x => blkMat finSumFinEquiv ((x.1.1 : GL (Fin d) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E))
            ((x.2.1 : GL (Fin d) (AE F E)) : Matrix (Fin d) (Fin d) (AE F E)) := by
        funext x; exact hi x.1 x.2
      have key := hb.comp ((hv.comp continuous_fst).prodMk (hv.comp continuous_snd))
      exact (continuous_congr fun x => (congrFun this x).symm).1 key
    · have : (fun x : UA σ J × UA σ J => ((((i x).1 : GL (Fin (d + d)) (AE F E))⁻¹ : GL (Fin (d + d)) (AE F E)) :
            Matrix (Fin (d + d)) (Fin (d + d)) (AE F E))) =
          fun x => blkMat finSumFinEquiv (((x.1.1 : GL (Fin d) (AE F E))⁻¹ : GL _ (AE F E)) : Matrix (Fin d) (Fin d) (AE F E))
            (((x.2.1 : GL (Fin d) (AE F E))⁻¹ : GL _ (AE F E)) : Matrix (Fin d) (Fin d) (AE F E)) := by
        funext x
        have h1 := hi x⁻¹.1 x⁻¹.2
        rw [Prod.mk.eta, map_inv] at h1
        exact h1
      have key := hb.comp ((hw.comp continuous_fst).prodMk (hw.comp continuous_snd))
      exact (continuous_congr fun x => (congrFun this x).symm).1 key
  · intro δ hδ
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (Subgroup.mem_subgroupOf.1 hδ)
    refine Subgroup.mem_subgroupOf.2 (MonoidHom.mem_range.2 ⟨blkGL finSumFinEquiv ((1 : GL (Fin d) E), g), ?_⟩)
    apply Units.ext
    change ((blkGL finSumFinEquiv ((1 : GL (Fin d) E), g) : GL _ E) : Matrix _ _ E).map (inclR (AF F)) = mat (i (1, δ))
    rw [val_blkGL, blkMat_map _ _ (map_zero _), hi]
    have h1 : mat δ = (g : Matrix _ _ E).map (inclR (AF F)) := by
      show δ.1.val = _
      rw [← hg]; rfl
    rw [h1]
    rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
end GlobalTheory.DoublingCont
