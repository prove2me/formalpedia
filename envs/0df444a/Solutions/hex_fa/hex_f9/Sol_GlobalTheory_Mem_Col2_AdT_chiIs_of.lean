-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.chiIs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:07:26.136485+00:00
-- url     : https://prove2.me/submissions/29325c63-b3ab-46e6-935e-0ac949817598

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelChoicesStandardTrueColumnsStatement
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_a8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLawsStatement
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesCompatibleTrueColumns
import Definitions.hex_56.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullHermitianColumnsTrueColumns
import Definitions.hex_83.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalFramesNearAdelicAtBadPrimesStatement
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepGroupElementOfChartLevelStatement
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalGroupElementEqLevelComponentBadPrimeStatement
import Definitions.hex_37.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepNearLiftsComponentMemLocalChartGroupStatement
import Definitions.hex_a5.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismsNearSameAdelicCongruentStatement
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismCongruentNearFrameReadingStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMiddleStepLevelInverseLiftsStatement
import Definitions.hex_dd.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGroupCharacterInverseTypeAtLiftsStatement
import Definitions.hex_2d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongruentAutomorphismsLiftStepGroupElementsStatement
import Definitions.hex_51.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLiftStatement
import Definitions.hex_af.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesShapeAtBadPrimeStatement
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTopStepLevelCongruentBlockSumOneStatement
import Definitions.hex_d1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepCharacterInverseTypeAtLiftsStatement
import Definitions.hex_8c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGLStatement
import Definitions.hex_a5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeFunctionalsEqMovedLevelFunctionalsStatement
import Definitions.hex_72.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeLatticeEqCompanionOfAdelicRepStatement
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBadPrimeOverBadPlaceOfChainStatement
import Definitions.hex_44.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLatticeIdealTrivialAtChainBadPrimesStatement
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConstantWeilCharacterValuesIsIntegralStatement
import Definitions.hex_ed.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdeleFieldIdentificationEqBaseChangeRingEqStatement
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Theorems.hex_e3.hex_d4.Thm_Formalism_ELL_FormalGroupPointsParam_sm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_71.hex_29.Thm_GlobalTheory_T_exists_stepGroupElement_of_chartLevel
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_T_rational_automorphisms_near_same_adelic_congruent
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT
variable {B : Base} {X : PreX B.toPre} {I : TC B X} (hOk : I.Ok) (hP : TC.Pins B X) {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι} {i : ℕ} {hi : i ≤ B.R.m}
  {bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F))} {Ch : Type} {chOf : (I.stp u a i).Cl → Ch} {K : Charts I l Z u a i hi bad chOf} {k : Ch → GA B (B.R.N i)}
  (hR : ReadsAt I l Z K k) (c : (I.stp u a i).Cl) {fb : SBof I a → GL (Fin ((I.rec7 l Z).R.N i)) (I.rec7 l Z).host.E} (hfb : FrNear I l Z a (k (chOf c)) fb)
  (hfin : ChiFin I l Z (K (chOf c)).lev)
  {dep : SBof I a → ℕ} {Rel : SBof I a → (Sp B.fields.E (B.R.N i) ≃ₗ[B.fields.E] Sp B.fields.E (B.R.N i)) → B.fields.K → Prop}
include hOk hP hR hfb hfin
namespace GlobalTheory.Mem.Col2.AdT
theorem _root_.solution (hd : ∀ P, 1 ≤ dep P ∧ dep P ≤ (I.cst a).D P)
    (hex : ∀ (κ : (I.stp u a i).G c.1) P, ∃ g', LiftsInv I κ P g')
    (h : ∀ (κ : (I.stp u a i).G c.1) (g g' : SBof I a → Sp B.fields.E (B.R.N i) ≃ₗ[B.fields.E] Sp B.fields.E (B.R.N i)) (z : SBof I a → B.fields.K), (∀ P, Rel P (g P) (z P) ∧ LiftsInv I κ P (g' P) ∧ CongE P.1 (dep P) (g P) (g' P)) →
      (((I.stp u a i).chr c.1 κ : B.fields.Kˣ) : B.fields.K) * ∏ P, z P = 1) :
    GlobalTheory.TwU.ChiIs (sm I l Z) (K (chOf c)).lev fb dep Rel := by
  intro κ g z hg
  obtain ⟨κ', -, hχ, hin⟩ := GlobalTheory.T.exists_stepGroupElement_of_chartLevel I hOk hP l Z u a i hi bad Ch chOf K k hR c fb hfb hfin κ
  choose g' hg' using hex κ'
  have e := h κ' g g' z fun P => ⟨(hg P).1, hg' P,
    GlobalTheory.T.rational_automorphisms_near_same_adelic_congruent I hOk l Z a i fb _ dep P κ.1 (g' P) (g P) (hg' P).1 (hd P).1 (hd P).2 (hin P _ (hg' P)) (hg P).2⟩
  rw [hχ]
  exact (map_mul B.embLL _ _).symm.trans ((congrArg B.embLL e).trans (map_one _))
end GlobalTheory.Mem.Col2.AdT
