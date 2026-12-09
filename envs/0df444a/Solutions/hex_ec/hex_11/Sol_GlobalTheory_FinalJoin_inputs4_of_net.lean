-- Prove2me | solution 1 for GlobalTheory.FinalJoin.inputs4_of_net
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T18:42:32.479587+00:00
-- url     : https://prove2.me/submissions/243e525e-afe0-4070-92ff-ef524fa587de

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndexBoundChosenFamilyOfIntrinsicHypothesesStatement
import Definitions.hex_30.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IndexBoundIntrinsicHypothesesNetBoundDegreeTwoStatement
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntrinsicIndexBoundOfFiniteNetHypothesesStatement
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIndexBoundHypothesesWithNetAllValuedPointsStatement
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RunNumericalConditionsOfIndexBoundBeyondThresholStatement
import Definitions.hex_17.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_44.hex_4a.Thm_GlobalTheory_FinalJoin_concl_of_inputs4
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_51.hex_4f.Thm_GlobalTheory_SplitConst_PB_base
import Theorems.hex_04.hex_26.Thm_GlobalTheory_T_exists_secNorm_inputsR_of_inputsNet
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_T_indexBoundChosenFamily_of_intrinsicHypotheses
import Theorems.hex_95.hex_7b.Thm_GlobalTheory_T_indexBoundIntrinsicHypotheses_netBound_degreeTwo
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open GlobalTheory GlobalTheory.FinalJoin
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 4000000
namespace GlobalTheory.FinalJoin
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} (X : WeightAlgebra.Prov D B P) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (large₂ : SizeData₂ D) (CL : ℝ) (H : KHyp) (Cq C2 A2 CT : ℝ) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j)
    (Tn nP nW : ℕ) (h0 : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hn : InputsNet large₂ (X j h1 h2) (kR CL) H 1 4 Cq 4 C2 A2 7 CT S ka wL wF Tn nP nW h0 nus)
    (ht : H.C1 = C2 ∧ H.A1 = A2 ∧ H.Cc = C2 ∧ H.Ac = A2 ∧ H.CRc = 7 ∧ 12 ≤ A2) (hp : PageAt large₂ C2 A2)
    (hs : PageSupp D large₂ B C2 A2 nW S wL) :
    ∃ n : SecNorm B,
      Inputs4 large₂ (PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (X j h1 h2)) (k4 large₂ CL) H 1 4 Cq 4 C2 A2 7 CT
        (scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S) ka wL wF Tn nP nW h0 nus ∧
      Concl (PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (X j h1 h2)) (scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S) ka wL wF Tn nus
        ((PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (X j h1 h2)).rk ka (n.base.Mlat j ka) * D.R.f * D.R.m * large₂.sc.b *
          large₂.de2) := by
  obtain ⟨n, hR⟩ := GlobalTheory.T.exists_secNorm_inputsR_of_inputsNet D B P j (X j h1 h2) large₂ (kR CL) H 1 4 Cq 4 C2 A2 7 CT S ka wL wF Tn nP nW h0 nus hn
  have hR' := GlobalTheory.T.indexBoundIntrinsicHypotheses_netBound_degreeTwo D _ P j _ large₂ CL H 1 4 Cq 4 C2 A2 7 CT _ ka wL wF Tn nP nW h0 _ hR
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := ht
  have hT : TieC (k4 large₂ CL) H 1 4 Cq 4 C2 A2 7 :=
    ⟨t1, t2, t3, t4, t5, rfl, rfl, t6, le_rfl, le_rfl, le_rfl, by norm_num [k4], le_rfl, le_rfl, by norm_num⟩
  let Y : WeightAlgebra.Prov D n.base P := fun j h1 h2 => PJ.tol2NormAlt n.N n.h0 n.h1 n.h2 n.h3 n.h4 (X j h1 h2)
  have h4 := GlobalTheory.T.indexBoundChosenFamily_of_intrinsicHypotheses D n.base P Y j h1 h2 large₂ (k4 large₂ CL) H 1 4 Cq 4 C2 A2 7 CT
    (scalarsWithNorm n.N n.h0 n.h1 n.h2 n.h3 n.h4 S) ka wL wF Tn nP nW h0 nus hR' hT hp hs
  exact ⟨n, h4, concl_of_inputs4 large₂ Y (k4 large₂ CL) H 1 4 Cq 4 C2 A2 7 CT j h1 h2 _ ka wL wF Tn nP nW h0 nus h4⟩
end GlobalTheory.FinalJoin
