-- Prove2me | solution 1 for GlobalTheory.BdSec.exists_eqn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:36.536746+00:00
-- url     : https://prove2.me/submissions/fec5a8e1-a9f5-41a8-8cbf-dfc21b3f8381

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGenerators
import Definitions.hex_33.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSnc
import Definitions.hex_24.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmooth
import Definitions.hex_1e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponent
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_37.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPotentialOfMetricExists
import Theorems.hex_68.hex_b3.Thm_GlobalTheory_BdSec_ratVal_prod_pow
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_c4.hex_6a.Thm_GlobalTheory_DivSec_mem_eqV
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_75.hex_92.Thm_GlobalTheory_ExtendLineBundle_algebraMap_germ
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_d2.hex_1d.Thm_GlobalTheory_PrimeSection_algebraMap_germ
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_df.hex_7e.Thm_ReciprocityTheory_AnForm_R_WMult_stalkId_eq_map_germ
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open GlobalTheory GlobalTheory.BdSec
open scoped ContDiff
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {m : ℕ} {C : Fin m → Closeds Y.X}
  {n : Fin m → Pts Y σ → ℝ} (hn : ∀ i, IsDivNorm (Y.an σ) (C i) (n i)) (mu : Fin m → ℕ)
variable {mu} {Δ : Y.Dv}
  (hΔ : ∀ y : Y.X, ∃ (g : Y.Fnˣ) (r : Y.X.presheaf.stalk y), Δ.IsEqn y g ∧ algebraMap _ Y.X.functionField r = (g : Y.Fn) ∧
    Ideal.span {r} = ∏ i, stalkId (Scheme.IdealSheafData.vanishingIdeal (C i)) y ^ mu i)
include hΔ
namespace GlobalTheory.BdSec
theorem _root_.solution (x : Pts Y σ) : ∃ e : Y.Fnˣ, ∀ z ∈ (DivSec.divPot hn).U x,
    z ∈ Var.eqnSet σ Δ e ∧ ratVal (e : Y.Fn) z = wSec hn mu x z := by
  have hg : ∀ i, genericPoint Y.X ∈ (DivSec.eqV hn i x).1 := fun i => gen_mem (mem_ptsIn.1 (DivSec.eq_spec hn i x).1)
  let a : Y.Fn := ∏ i, fnOf _ (hg i) (DivSec.eqT hn i x) ^ mu i
  have key : ∀ z ∈ (DivSec.divPot hn).U x, ∃ g : Y.Fnˣ, Δ.IsEqn (under z) g ∧ UnitAt (under z) (a / g) := fun z hz => by
    obtain ⟨g, r, h₁, h₂, h₃⟩ := hΔ (under z)
    have hz' : ∀ i, under z ∈ (DivSec.eqV hn i x).1 := fun i => mem_ptsIn.1 (DivSec.mem_eqV hn hz i)
    have h₄ : ∀ i, stalkId (Scheme.IdealSheafData.vanishingIdeal (C i)) (under z) ^ mu i =
        Ideal.span {Y.X.presheaf.germ _ _ (hz' i) (DivSec.eqT hn i x) ^ mu i} := fun i => by
      rw [ReciprocityTheory.AnForm.R.WMult.stalkId_eq_map_germ _ _ (DivSec.eqV hn i x) (hz' i), (DivSec.eq_spec hn i x).2.1,
        Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow]
    rw [Finset.prod_congr rfl fun i _ => h₄ i, Ideal.prod_span_singleton, Ideal.span_singleton_eq_span_singleton] at h₃
    obtain ⟨u, hu⟩ := h₃
    refine ⟨g, h₁, u, u.isUnit, (eq_div_iff g.ne_zero).2 ?_⟩
    rw [← h₂, ← map_mul, mul_comm, hu, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, algebraMap_germ]
  have ha : a ≠ 0 := by
    obtain ⟨g, -, h⟩ := key x ((DivSec.divPot hn).mem_U x)
    exact (div_ne_zero_iff.1 h.ne_zero).1
  refine ⟨Units.mk0 a ha, fun z hz => ⟨?_, ?_⟩⟩
  · obtain ⟨g, h₁, h₂⟩ := key z hz
    exact h₁.iff_unitAt.2 h₂
  · refine (ratVal_prod_pow _ mu (fun i => regAt_fnOf (mem_ptsIn.1 (DivSec.mem_eqV hn hz i)) _ _) Finset.univ).2.trans ?_
    exact Finset.prod_congr rfl fun i _ => by rw [ratVal_fnOf (DivSec.mem_eqV hn hz i)]
end GlobalTheory.BdSec
