-- Prove2me | solution 1 for GlobalTheory.KerLatS.charts_read_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:43:42.154488+00:00
-- url     : https://prove2.me/submissions/0bb5bcc2-c69b-4b97-81af-a16b4dca5cc5

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_ed.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralFormsStatement
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepChartsStatement
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleChainMiddleStageChartsJoinedMemberStatement
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_04.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartsReadingStepZeroStatement
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeLocalBasisIffUnimodularCompanionStatement
import Definitions.hex_b8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexValueDetShiftMulRatSpanStatement
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsLatticeAtClassIffTwistedPolynomialStatement
import Definitions.hex_cb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueChainsKernelDatumSourceSideLattice
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_19.hex_b9.Thm_GlobalTheory_T_exists_charts_reading_step_zero
import Theorems.hex_e5.hex_b4.Thm_GlobalTheory_T_exists_memberStep_charts
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_T_tupleChain_middleStage_charts_joined_member
import Theorems.hex_4d.hex_51.Thm_GlobalTheory_TwU_KapLawLt_stab
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.KerLatS
namespace GlobalTheory.KerLatS
theorem _root_.solution {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (hPins : TC.Pins B X) (l : I.Laws)
    (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (him : i < B.R.m) :
    ∃ (bad : Set (HeightOneSpectrum (𝓞 B.host.F))) (Ch : Type) (chOf : (I.stp u a i).Cl → Ch)
      (K : ∀ β : Ch, LevelChart (I.rec7 l Z) (B.T u) bad i hi (fun c : {c // chOf c = β} => (I.chain l u a).stab i c.1)
        (fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c.1))), I.ReadsK l Z u a i hi chOf K := by
  classical
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · exact GlobalTheory.T.exists_charts_reading_step_zero I hOk hPins l Z u a
  · obtain ⟨Ch0, _, chOf0, K0, hK0, -⟩ := GlobalTheory.T.exists_memberStep_charts I hOk hPins l Z u i hi
    obtain ⟨Ch, _, chOf, K, -, hK, -⟩ := GlobalTheory.T.tupleChain_middleStage_charts_joined_member I hOk hPins l Z u a ((I.Q a).image fun P => P.under (𝓞 B.host.F)) i hi
      Ch0 chOf0 K0 h1 him (fun v => Finset.mem_image) hK0
    exact ⟨_, Ch, chOf, K, hK⟩
end GlobalTheory.KerLatS
