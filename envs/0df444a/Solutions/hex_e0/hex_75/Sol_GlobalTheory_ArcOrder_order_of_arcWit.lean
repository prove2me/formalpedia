-- Prove2me | solution 1 for GlobalTheory.ArcOrder.order_of_arcWit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:18:47.306837+00:00
-- url     : https://prove2.me/submissions/4fd071e0-6543-4145-bc07-1a213792aa66

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrameOfFreeSec
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
import Definitions.hex_24.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDataPsiValuationEqHalfForm
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SemiAbelianModelDeterminedByGenericFibre
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_5f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPeriod
import Theorems.hex_4d.hex_79.Thm_GlobalTheory_ArcOrder_eval_natMul
import Theorems.hex_fb.hex_d7.Thm_GlobalTheory_ArcOrder_exists_sabMap_of_generic
import Theorems.hex_67.hex_3f.Thm_GlobalTheory_ArcOrder_exists_form
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_ArcIdentity_exists_form
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b6.hex_36.Thm_GlobalTheory_CM_SelfDualDatum_exists_form
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a9.hex_f3.Thm_GlobalTheory_LocM_InvFun_eval_equiv
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_bb.hex_88.Thm_GlobalTheory_SharpObj_exists_form
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_ThetaComplement_exists_form
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_ZH_PerpTorus_exists_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ArcOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
namespace GlobalTheory.ArcOrder
theorem _root_.solution {O O₂ : Type} [CommRing O] [CommRing O₂] {β : O →+* c.F} {β₂ : O₂ →+* c.F}
    (Z : Model Xo c β) (Y : Model Xo c β₂) (BD : EffCartierData Z.X) (φ : InvFun (𝓞 E))
    (hφ : ∀ (n : ℕ) (k : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), φ.toFun n (fun a b => k * B a b) = k * φ.toFun n B)
    (hpol : IsPhiDiv φ Z BD) {O' : Type} [CommRing O'] [IsDomain O'] {b : O₂ →+* O'} {a : ArcIn D l β₂ O' b}
    [Module.Finite (𝓞 E) a.D₀.X] {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : CDvr V) {f : O' →+* V} {u : V}
    {χ' : Sp V ⟶ Y.X} (hfi : Function.Injective f) (A : ArcWit Y a (maximalIdeal V) f u χ')
    (y : Sp (FractionRing V) ⟶ Xo.XF c) (χ : Sp V ⟶ Z.X) (hZ : jK V ≫ χ = y ≫ Z.j) (hY : jK V ≫ χ' = y ≫ Y.j)
    {ϖ : V} (hϖ : Irreducible ϖ) (v : Vˣ) (k : ℕ) (hu : u = v * ϖ ^ k) :
    ∃ n : ℕ, (n : ℝ) = k * φ.eval a.D₀.X (fun p q => (a.be p q : ℝ)) ∧
      idlAlong BD.idealSheaf χ = Ideal.span {ϖ ^ n} := by
  have := hV.1
  have := hV.2.2
  obtain ⟨be, hbe, hmon, hform⟩ := exists_form hfi A hϖ v k hu
  obtain ⟨m⟩ := exists_sabMap_of_generic Z Y hV y χ χ' hZ hY A.m
  have hr : Set.range (jK V ≫ χ) ⊆ Set.range Z.j := by
    rintro _ ⟨p, rfl⟩
    exact ⟨y p, by rw [hZ]; rfl⟩
  obtain ⟨n, hn, hid⟩ := hpol V hV ϖ hϖ χ A.t m A.P hr be hbe hmon
  refine ⟨n, hn.trans ?_, hid⟩
  have e : φ.evalZ be = φ.eval a.D₀.X (fun p q => ((be (A.e p) (A.e q) : ℤ) : ℝ)) := (φ.eval_equiv A.e _).symm
  rw [e]
  simp_rw [hform]
  push_cast
  exact eval_natMul φ hφ k _
end GlobalTheory.ArcOrder
