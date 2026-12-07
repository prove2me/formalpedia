-- Prove2me | Theorems.hex_37.hex_d6.Thm_GlobalTheory_TateChart_isMetric_chernIsFlat_of_isTate
-- name    : GlobalTheory.TateChart.isMetric_chernIsFlat_of_isTate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:34:09.251238+00:00
-- url     : https://prove2.me/theorems/37d62102-6d97-560a-b138-83eff5981fc1
-- title:
--   Tate Chart: is Metric chern Is Flat of is Tate
-- statement:
--   The Tate Chart construction uses the is Metric chern Is Flat of is Tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateWeightPeriodChart.lean#L70-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateWeightPeriodChart.lean#L70-L120

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_30.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetricStatement
import Definitions.hex_34.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubicalStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_16.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricRatioPeriodicConstantStatement
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartLatticeInvarianceStatement
import Definitions.hex_c6.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartContinuousFibreStatement
import Definitions.hex_90.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineBundlePeriodFramingStatement
import Definitions.hex_00.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTateMetricPeriodFormulaStatement
import Definitions.hex_37.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateWeightPeriodChart
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_17.hex_19.Thm_GlobalTheory_ArInt_Model_IsConst_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_HermLB_Isometric_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_ThetaRR_dbl_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory GlobalTheory.TateChart
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (IsPeriodMap IsFactor IsBundleIso mulPullFactor transl mulN)

theorem GlobalTheory.TateChart.isMetric_chernIsFlat_of_isTate : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k), IsRegSurf p → ∀ (P : PPAS S), IsArithVar (P.A.hom ≫ p) (P.g + 1) → ∀ (h : VMetric p (omega P.A) P.g) (L : HermLB (P.A.hom ≫ p)), IsTheta P L.B → ∀ (w : LB.Iso (L.pull (dbl P) (dbl_comp P p)).B (L.pow 4).B), w.IsGen → ∀ u : ∀ σ : k →+* ℂ, CxPts (P.A.hom ≫ p) σ → ℝ, (∀ σ, Continuous (u σ)) → IsTate (dbl P) (dbl_comp P p) L w u → ∀ (σ : k →+* ℂ) (c : AlgChart p σ 1) (τ : V 1 → Matrix (Fin P.g) (Fin P.g) ℂ) (ex : Pt (V 1) P.g → CxPts (P.A.hom ≫ p) σ) (j : Fl P.g → Pt (V 1) P.g → ℂ) (m : Pt (V 1) P.g → ℝ), IsPeriodChart h c τ ex → IsFramed L c.e.target τ ex j m → IsDatum c.e.target τ (stdLat P.g) j m → InducesPolarisation c.e.target τ (stdLat P.g) j → IsMetric c.e.target τ (stdLat P.g) j (fun Q => m Q * Real.exp (-u σ (ex Q))) ∧ ChernIsFlat c.e.target τ (fun Q => m Q * Real.exp (-u σ (ex Q))) := by sorry
