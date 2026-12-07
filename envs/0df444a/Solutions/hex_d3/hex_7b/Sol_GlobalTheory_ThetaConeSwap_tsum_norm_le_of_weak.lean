-- Prove2me | solution 1 for GlobalTheory.ThetaConeSwap.tsum_norm_le_of_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:32.394706+00:00
-- url     : https://prove2.me/submissions/7cf07464-238a-4f7a-8f28-7db9ec0dcaa2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIntegralFinite
import Theorems.hex_11.hex_b4.Thm_GlobalTheory_ThetaConeSwap_tsum_norm_pureA_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_CoverDS_exists_decomp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d5.hex_9c.Thm_GlobalTheory_VacUnique_exists_decomp
import Theorems.hex_ee.hex_6b.Thm_GlobalTheory_WeilM_summable_norm_of_mem_schA
import Theorems.hex_c0.hex_88.Thm_GlobalTheory_XTermDecay_exists_decomp
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaConeSwap
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay GlobalTheory.XTermDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThetaConeSwap
theorem _root_.solution {T : Type} (Ψ : T → (κ → AF F) → ℂ) (hΨ : ∀ t, Ψ t ∈ schA F κ)
    (hb : ∀ l ∈ (adeleClass F).adm κ, ∃ C : ℝ, ∀ t, ‖l (Ψ t)‖ ≤ C) :
    ∃ C : ℝ, ∀ t, ∑' ξ : κ → F, ‖Ψ t (fun i => algebraMap F (AF F) (ξ i))‖ ≤ C := by
  obtain ⟨m, g, f, hg, hdec, hf⟩ := exists_decomp Ψ hΨ hb
  choose p C hp hC hpC using fun j => tsum_norm_pureA_le (hg j)
  choose D hD using fun j => hf j (p j) (hp j)
  refine ⟨∑ j, C j * D j, fun t => ?_⟩
  have hs : ∀ j, Summable fun ξ : κ → F => ‖pureA F (f j t) (g j) (fun i => algebraMap F (AF F) (ξ i))‖ := fun j =>
    summable_norm_of_mem_schA F (Submodule.subset_span ⟨f j t, g j, hg j, rfl⟩)
  calc _ ≤ ∑' ξ : κ → F, ∑ j, ‖pureA F (f j t) (g j) (fun i => algebraMap F (AF F) (ξ i))‖ := by
        refine (summable_norm_of_mem_schA F (hΨ t)).tsum_le_tsum (fun ξ => ?_) (summable_sum fun j _ => hs j)
        rw [hdec t, Finset.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ j, ∑' ξ : κ → F, ‖pureA F (f j t) (g j) (fun i => algebraMap F (AF F) (ξ i))‖ :=
        Summable.tsum_finsetSum fun j _ => hs j
    _ ≤ _ := Finset.sum_le_sum fun j _ => (hpC j _).trans (mul_le_mul_of_nonneg_left (hD j t) (hC j))
end GlobalTheory.ThetaConeSwap
