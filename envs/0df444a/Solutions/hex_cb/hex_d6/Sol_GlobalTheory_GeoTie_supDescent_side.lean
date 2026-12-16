-- Prove2me | solution 1 for GlobalTheory.GeoTie.supDescent_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:55:57.894389+00:00
-- url     : https://prove2.me/submissions/a2eeb7df-df50-41c1-ac6f-b4f0156f0295

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_c0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormEqOfMemClosure
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_6d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBallStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulMemSupLatticeOfMemLocalUnitBallStatement
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExistsStatement
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisRationalFormsLocalUnitBallStatement
import Definitions.hex_00.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitBallFiniteUnramifiedDescentComplexPadicStatement
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteUnramifiedApproximationPadicStatement
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbeddingStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisTer
import Definitions.hex_3c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
import Theorems.hex_7e.hex_03.Thm_GlobalTheory_GeoTie_mem_span_locBall
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c6.hex_e3.Thm_GlobalTheory_GeoTie_tmul_mem_ratForms
import Theorems.hex_bc.hex_bb.Thm_GlobalTheory_GeoTie_valAt_tmul
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_T_exists_basis_rationalForms_local_unit_ball
import Theorems.hex_81.hex_9e.Thm_GlobalTheory_T_one_tmul_mem_supLattice_of_mem_localUnitBall
import Theorems.hex_1d.hex_d8.Thm_GlobalTheory_T_supLatticeRationalForm_mem_localUnitBall
import Theorems.hex_e1.hex_58.Thm_GlobalTheory_T_unitBall_finite_unramified_descent_complexPadic
import Theorems.hex_98.hex_9a.Thm_GlobalTheory_T_weight_vector_realization_exists
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.GeoTie
theorem _root_.solution : ∀ (D : D7) (Γ : Type) [Group Γ] [Fintype Γ] (Pl0 I0 T1 : Type) (A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m) (T0 : CoreJ D) [Algebra T0.Q.c.F D.what₂.LL] (Rl : RealDat3 D A3 T0.Q.c.F) (cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : NX.RatDat D.ntw) (YS : NX.NExpRealS Rl cG S) (κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)) (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec) (fw : FWTie T0 Rl.toRealDat κ v₀) (i : D.ntw.Tw) (iC : FractionRing (D.ntw.O i) →+* ℂ_[D.ntw.l i]), (∀ x, ‖iC x‖ ≤ 1 ↔ x ∈ (algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i))).range) → ∀ (b : Bool) (j : Fin D.R.m), SupDescent YS fw iC b j := by
  intro D Γ _ _ Pl0 I0 T1 A3 T0 _ Rl cG S YS κ v₀ fw i iC hiC b j
  have hA := GlobalTheory.T.supLatticeRationalForm_mem_localUnitBall D Γ Pl0 I0 T1 A3 T0 Rl cG S YS κ v₀ fw i iC hiC b j
  have hbdd := GlobalTheory.T.weight_vector_realization_exists D Γ Pl0 I0 T1 A3 T0 Rl cG S YS κ v₀ fw i iC hiC b j hA
  have h1 : iC (1 : NX.KB S i b) = 1 := map_one iC
  unfold SupDescent
  apply le_antisymm
  · rw [NX.Bsup, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    apply Submodule.subset_span
    refine ⟨tmul_mem_ratForms (b := b) (kurAt YS iC b).one_mem x, fun z => ?_⟩
    rw [valAt_tmul, h1, one_mul]
    exact hA x hx z
  · rw [Submodule.span_le]
    intro x hx
    have h := mem_span_locBall YS fw iC b j hiC (GlobalTheory.T.exists_basis_rationalForms_local_unit_ball D Γ Pl0 I0 T1 A3 T0 Rl cG S YS κ v₀ fw i iC hiC b j hbdd) (GlobalTheory.T.unitBall_finite_unramified_descent_complexPadic D Γ Pl0 I0 T1 A3 T0 Rl cG S YS κ v₀ fw i iC hiC b j hbdd) x hx
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨f, hf, rfl⟩
    exact GlobalTheory.T.one_tmul_mem_supLattice_of_mem_localUnitBall D Γ Pl0 I0 T1 A3 T0 Rl cG S YS κ v₀ fw i iC hiC b j f hf
end GlobalTheory.GeoTie
