-- Prove2me | solution 2 for GlobalTheory.LocM.exists_isCompl_equiv_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:34:49.990652+00:00
-- url     : https://prove2.me/submissions/2d4cfb29-5dcf-4752-a642-11334d2f56bd

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormEqOneAddMul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_37.Thm_GlobalTheory_LocM_At_FlP_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
namespace GlobalTheory.LocM
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (I : Ideal O)
    (ψ : M →ₗ[O] O ⧸ I) (x : M) (hx : ψ x = 1) (hIx : ∀ r ∈ I, r • x = 0) :
    ∃ l : Submodule O M, (∃ l', IsCompl l l') ∧ Nonempty (l ≃ₗ[O] O ⧸ I) := by
  let σ : (O ⧸ I) →ₗ[O] M := Submodule.liftQ I (LinearMap.toSpanSingleton O M x) fun r hr => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact hIx r hr
  have hσ : ∀ u, ψ (σ u) = u := by
    intro u
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    show ψ (σ (Submodule.Quotient.mk r)) = _
    rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, map_smul, hx, Algebra.smul_def, mul_one]
    rfl
  have hinj : Function.Injective σ := Function.LeftInverse.injective hσ
  let f : M →ₗ[O] LinearMap.range σ := (σ ∘ₗ ψ).codRestrict _ fun m => LinearMap.mem_range_self σ _
  refine ⟨LinearMap.range σ, ⟨_, LinearMap.isCompl_of_proj (f := f) ?_⟩, ⟨(LinearEquiv.ofInjective σ hinj).symm⟩⟩
  rintro ⟨_, u, rfl⟩
  exact Subtype.ext (congrArg σ (hσ u))
end GlobalTheory.LocM
