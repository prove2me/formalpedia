-- Prove2me | solution 1 for PositivityTheory.Xgn.TeichmullerTest.th_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:08.174563+00:00
-- url     : https://prove2.me/submissions/413c2ce6-9ab3-4a3e-a48a-a2a0cca33fa3

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_eb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LemmaBTHoldsStatement
import Definitions.hex_eb.hex_4b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsDerAtOneCompOfIsDiffOf
import Definitions.hex_a0.hex_9a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyIdempotent
import Definitions.hex_92.hex_cb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FunctionFamilyChartFacts
import Definitions.hex_f3.hex_d7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestCharacterExists
import Definitions.hex_75.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TeichmullerTestFunction
import Theorems.hex_3e.hex_50.Thm_PositivityTheory_Xgn_TeichmullerTest_mem_spanOver
import Theorems.hex_f1.hex_09.Thm_PositivityTheory_Xgn_TeichmullerTest_toN_zero
import Theorems.hex_6f.hex_99.Thm_PositivityTheory_Xgn_TeichmullerTest_fromN_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TeichmullerTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O₀ : Type} [CommRing O₀] {β : O₀ →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  {F : Type} [Field F] {𝔐 : HodgeCpt Y S y} {p : ℕ} {G : GenTors 𝔐 p} {O : Type} [CommRing O] [Algebra O Ω]
  {c' : ∀ k, J k} (P : ChartPack G O c') (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F)
  (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)})) (C : Type) [Field C] [Algebra O C] [Algebra Ω C]
variable {C}
namespace PositivityTheory.Xgn.TeichmullerTest
theorem _root_.solution (RC : Subalgebra O C) (hsec : IsSec pq sc) {r : ℕ} (v : Fin r → 𝔐.Li)
    (θ : Module.Dual (CR O y c') P.L →ₗ[CR O y c'] omega (P.Γ₁.btOrder ⊤))
    (hθ : ∀ (f : augIdeal (P.Γ₁.btOrder ⊤)) w,
      θ w = (augIdeal (P.Γ₁.btOrder ⊤)).toCotangent f ↔ P.Γ₁.IsDerAtOne P.i₁ P.M p f.1.1 w)
    (hid : ∀ a ∈ P.Γ₁.btOrder ⊤, (fun t => a (toN sc (fromN pq t))) ∈ P.Γ₁.btOrder ⊤)
    (z : ((Fin (D.p + D.q) → F) → C) × (Fin r → C)) :
    z ∈ spanOver RC (Prod.map (bcMap Ω C _) (bcMap Ω C _) '' (thLat P pq sc v : Set _)) ↔
      z ∈ TH RC (kap O y c' C) (P.Γ₁.btOrder ⊤) (toN sc) (fromN pq) θ (evv P C v) := by
  have hπs : ∀ x : Fin (D.p + D.q) → F, fromN pq (toN sc x) = x := fun x => funext fun k => hsec.1 (x k)
  rw [mem_spanOver]
  refine ⟨fun h => (Submodule.span_le.2 ?_) h, fun h => (Submodule.span_le.2 ?_) h⟩
  · rintro _ ⟨q, hq, rfl⟩
    change (bcMap Ω C _ q.1, bcMap Ω C _ q.2) ∈ TH RC (kap O y c' C) (P.Γ₁.btOrder ⊤) (toN sc) (fromN pq) θ (evv P C v)
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨⟨h, hh, e1⟩, h0, f, u, hf, hu, hm⟩ := hq
      have e2 : f = fun t => h (toN sc (fromN pq t)) := by
        funext t
        refine Subtype.ext ?_
        rw [hf, ← e1]
        rfl
      have hA : f ∈ P.Γ₁.btOrder ⊤ := e2 ▸ hid h hh
      have hI : (⟨f, hA⟩ : P.Γ₁.btOrder ⊤) ∈ augIdeal (P.Γ₁.btOrder ⊤) := by
        change f 1 = 0
        refine Subtype.ext ?_
        rw [hf, fromN_one, h0]
        rfl
      refine Submodule.subset_span ⟨⟨_, hI⟩, u, fun t => ?_, (hθ _ _).2 hu, Prod.ext ?_ ?_⟩
      · change f (toN sc (fromN pq t)) = f t
        refine Subtype.ext ?_
        rw [hf, hf, hπs]
      · funext x
        change algebraMap Ω C (q.1 x) = algebraMap Ω C ((f (toN sc x) : CR O y c') : Ω)
        rw [hf, hπs]
      · funext k
        exact congrArg (algebraMap Ω C) (hm k)
    | zero => rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Prod.fst_add, Prod.snd_add, map_add, map_add]; exact Submodule.add_mem _ ha hb
    | neg a _ ha => rw [Prod.fst_neg, Prod.snd_neg, map_neg, map_neg]; exact Submodule.neg_mem _ ha
  · rintro _ ⟨f, u, hf, hu, rfl⟩
    refine Submodule.subset_span ⟨(fun x => ((f.1.1 (toN sc x) : CR O y c') : Ω), fun k => P.j u (v k)),
      AddSubgroup.subset_closure ⟨⟨f.1.1, f.1.2, rfl⟩, ?_, f.1.1, u, fun t => ?_, (hθ _ _).1 hu, fun _ => rfl⟩, rfl⟩
    · have h1 : f.1.1 1 = 0 := f.2
      change ((f.1.1 (toN sc 0) : CR O y c') : Ω) = 0
      rw [toN_zero, h1]
      rfl
    · change _ = ((f.1.1 (toN sc (fromN pq t)) : CR O y c') : Ω)
      rw [hf]
end PositivityTheory.Xgn.TeichmullerTest
