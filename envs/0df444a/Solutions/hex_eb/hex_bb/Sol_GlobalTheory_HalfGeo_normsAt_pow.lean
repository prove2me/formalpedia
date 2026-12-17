-- Prove2me | solution 1 for GlobalTheory.HalfGeo.normsAt_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:44:35.957656+00:00
-- url     : https://prove2.me/submissions/26412825-8ed6-48f1-b57b-499ddf106904

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Definitions.hex_72.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPower
import Definitions.hex_ab.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPower
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResult
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_CoverNorm_isRatSec_pull_pow
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_45.hex_db.Thm_GlobalTheory_EquivDesc_mem_chart
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_LN_Frames_mem_chart
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a8.hex_bc.Thm_GlobalTheory_MoveCalc_mem_chart
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_PushInv_mem_chart
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_b4.hex_2b.Thm_GlobalTheory_SecGlue_mem_chart
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_8e.hex_00.Thm_GlobalTheory_SymLiftFrame_mem_chart
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_fc.hex_c7.Thm_GlobalTheory_TrueGeo_InducedPow_mem_chart
import Theorems.hex_9a.hex_68.Thm_GlobalTheory_TrueGeo_InducedPow_unitAt_pow
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_TrueGeo_InducedPow_valAt_pow
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_cf.hex_6c.Thm_GlobalTheory_TrueGeo_Res_valAt_pow
import Theorems.hex_24.hex_d1.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_pow
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_TwistUnit_unitAt_pow
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_b1.hex_6e.Thm_GlobalTheory_ZH_CrdIso_mem_chart
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_af.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_T0_LocAt_unitAt_pow
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HalfGeo
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y} {L : LB V.X} {p : ℕ}
    {W : Y.X.Opens} {f : Y.X → Y.Fn} {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ}
    (h : NormsAt V L p W f l) (k : ℕ) :
    NormsAt V (lbPow L k) p W (fun y => f y ^ k) fun v e y => (k : ℝ) * l v e y := by
  obtain ⟨r, hr, hu, hf⟩ := h
  have key : ∀ (g : Y.Fn) (i : ((lbPow L k).pull V.j).ι),
      V.φ (g ^ k) * ((r (fun _ => i PUnit.unit PUnit.unit) ^ k : V.G.functionFieldˣ) : V.G.functionField) =
        (V.φ g * (r (fun _ => i PUnit.unit PUnit.unit) : V.G.functionField)) ^ k := by
    intro g i
    rw [map_pow, Units.val_pow_eq_pow_val, mul_pow]
  refine ⟨fun i => r (fun _ => i PUnit.unit PUnit.unit) ^ k, isRatSec_pull_pow L V.j k hr, ?_, ?_⟩
  · intro i x hx
    show UnitAt x (V.φ (f (V.π x) ^ k) * _)
    erw [key]
    exact InducedPow.unitAt_pow (hu _ x (InducedPow.mem_chart L V.j k hx)) k
  · intro v hv e y hy z yt i e₁ e₂ hi
    have hi' : ⊤ ≤ yt ⁻¹ᵁ L.U (i PUnit.unit PUnit.unit) := fun x hx => Set.mem_iInter.1 (hi hx) PUnit.unit
    have H := hf v hv e y hy z yt (fun _ => i PUnit.unit PUnit.unit) e₁ e₂ hi'
    have hmem : below z ∈ (L.pull V.j).U (fun _ => i PUnit.unit PUnit.unit) := by
      have h1 : (z ≫ V.j) (IsLocalRing.closedPoint _) ∈ L.U (i PUnit.unit PUnit.unit) := by
        rw [← e₂]
        exact hi' (Set.mem_univ _)
      exact Set.mem_iInter.2 fun _ => h1
    have hπ : V.π (below z) = below y.1 := by
      rw [← e₁]
      rfl
    have hU := hu _ _ hmem
    rw [hπ] at hU
    show (k : ℝ) * l v e y = Real.log (e.w (TrueGeo.valAt z (V.φ (f (below y.1) ^ k) * _)))
    erw [key, InducedPow.valAt_pow _ hU.regAt, map_pow, Real.log_pow, H]
end GlobalTheory.HalfGeo
