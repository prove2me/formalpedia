-- Prove2me | solution 1 for GlobalTheory.ConeFubini.iter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:24:13.34834+00:00
-- url     : https://prove2.me/submissions/64937ba1-f698-4977-bbec-b611a4c82085

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_60.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerEvalConfigFirst
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeFubini
namespace GlobalTheory.ConeFubini
theorem _root_.solution {K L Y : Type} [MeasurableSpace K] [MeasurableSpace L] [MeasurableSpace Y]
    (μK : Measure K) (μ : Measure L) (μY : Measure Y) [SFinite μK] [SFinite μ] [SFinite μY]
    (g : K → L → Y → ℂ) (hg : Integrable (fun p : K × (L × Y) => g p.1 p.2.1 p.2.2) (μK.prod (μ.prod μY))) :
    ∫ y, ∫ k, ∫ l, g k l y ∂μ ∂μK ∂μY = ∫ k, ∫ l, ∫ y, g k l y ∂μY ∂μ ∂μK := by
  set h : K × (L × Y) → ℂ := fun p => g p.1 p.2.1 p.2.2 with hh

  have hR : ∫ k, ∫ l, ∫ y, g k l y ∂μY ∂μ ∂μK = ∫ p, h p ∂(μK.prod (μ.prod μY)) := by
    rw [integral_prod h hg]
    refine integral_congr_ae ?_
    filter_upwards [hg.prod_right_ae] with k hk
    exact (integral_prod (fun q : L × Y => g k q.1 q.2) hk).symm

  let e : Y × (K × L) ≃ᵐ K × (L × Y) := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e (μY.prod (μK.prod μ)) (μK.prod (μ.prod μY)) :=
    (measurePreserving_prodAssoc μK μ μY).comp (Measure.measurePreserving_swap)
  have hg' : Integrable (h ∘ e) (μY.prod (μK.prod μ)) := (he.integrable_comp_emb e.measurableEmbedding).2 hg
  have hL : ∫ y, ∫ k, ∫ l, g k l y ∂μ ∂μK ∂μY = ∫ p, h p ∂(μK.prod (μ.prod μY)) := by
    rw [← he.integral_comp e.measurableEmbedding h, integral_prod (fun x => h (e x)) hg']
    refine integral_congr_ae ?_
    filter_upwards [hg'.prod_right_ae] with y hy
    exact (integral_prod (fun q : K × L => g q.1 q.2 y) hy).symm
  rw [hL, hR]
end GlobalTheory.ConeFubini
