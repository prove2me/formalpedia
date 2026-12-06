-- Prove2me | Theorems.hex_30.hex_01.Thm_GlobalTheory_ConvSmooth_contDiff_convR_lift_oneP
-- name    : GlobalTheory.ConvSmooth.contDiff_convR_lift_oneP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:06:15.781884+00:00
-- url     : https://prove2.me/theorems/30012a58-8275-5fd8-a5b3-5cebcb543228
-- title:
--   Conv Smooth: cont Diff conv R lift one P
-- statement:
--   The Conv Smooth construction uses the cont Diff conv R lift one P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffRightConvolutionAlongOneParameterProduct.lean#L181-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffRightConvolutionAlongOneParameterProduct.lean#L181-L194

import Mathlib
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_66.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SetIntegralNormRmulLe
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousIntegralInvMulOfLocallyIntegrable
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousSetIntegralConstTermOn
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_db.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffRightConvolutionAlongOneParameterProduct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.ConvSmooth
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ConvSmooth.contDiff_convR_lift_oneP : ∀ {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ → ∀ {f : GA D V → ℂ}, f ∈ GlobalTheory.Orb.CcGA V → ∀ (F : GlobalTheory.AutomorphicL2Unitary.DividedPowerChartLift V μ) (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ i, Xs i ∈ lieAt V (τs i)) → ∀ g : GA D V, ContDiff ℝ ∞ fun t : Fin k → ℝ => GlobalTheory.AutomorphicL2Unitary.convR μ f (GlobalTheory.AutomorphicL2Unitary.lift (GQ V) F) (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod) := by sorry
