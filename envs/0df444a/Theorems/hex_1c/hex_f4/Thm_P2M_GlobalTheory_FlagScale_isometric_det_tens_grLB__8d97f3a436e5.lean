-- Prove2me | Theorems.hex_1c.hex_f4.Thm_P2M_GlobalTheory_FlagScale_isometric_det_tens_grLB__8d97f3a436e5
-- name    : P2M_GlobalTheory_FlagScale_isometric_det_tens_grLB__8d97f3a436e5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:33:55.627758+00:00
-- url     : https://prove2.me/theorems/1cf42301-978d-55ed-a4e5-7ba4ef206f5d
-- title:
--   P2 M Global Theory Flag Scale isometric det tens gr LB  8d97f3a436e5: P2 M Global Theory Flag Scale isometric det tens gr LB  8d97f3a436e5
-- statement:
--   The P2 M Global Theory Flag Scale isometric det tens gr LB  8d97f3a436e5 construction uses the P2 M Global Theory Flag Scale isometric det tens gr LB  8d97f3a436e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChernScalingDegree.lean#L47-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagChernScalingDegree.lean#L47-L66

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelations
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_61.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcInvariantUnderScalingStatement
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScalingStatement
import Definitions.hex_4d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDetZeroRankMetricStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagChernScalingDegree
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_ArInt_Model_IsConst_tens
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagScale

theorem P2M_GlobalTheory_FlagScale_isometric_det_tens_grLB__8d97f3a436e5 {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {E : X.Modules} {N : ℕ}
    {h : VMetric p E N} (H : h.IsCInf) (fl : Vert.Flag E N) (i : Fin N) :
    ((VMetric.det (H.restrict (fl.isSubbundle i.castSucc) (fl.isVB i.castSucc))).tens (VMetric.grLB fl i H)).Isometric
      (VMetric.det (H.restrict (fl.isSubbundle i.succ) (fl.isVB i.succ))) := by sorry

alias «GlobalTheory».«FlagScale».«isometric_det_tens_grLB'» := P2M_GlobalTheory_FlagScale_isometric_det_tens_grLB__8d97f3a436e5
