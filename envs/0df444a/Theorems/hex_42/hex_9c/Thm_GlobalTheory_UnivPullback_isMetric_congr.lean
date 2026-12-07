-- Prove2me | Theorems.hex_42.hex_9c.Thm_GlobalTheory_UnivPullback_isMetric_congr
-- name    : GlobalTheory.UnivPullback.isMetric_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:31:07.223801+00:00
-- url     : https://prove2.me/theorems/429cb9f9-3ff4-51ed-96a8-318317301412
-- title:
--   Univ Pullback: is Metric congr
-- statement:
--   The Univ Pullback construction uses the is Metric congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFormUniversalFlatChern.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFormUniversalFlatChern.lean#L83-L85

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidityStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_b7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChern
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
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff Real
open GlobalTheory GlobalTheory.UnivPullback
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Set E} {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.UnivPullback.isMetric_congr {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {m : Pt E g → ℝ}
    (h : IsMetric B τ M j m) (hE : EqOn τ τ' B) : IsMetric B τ' M j m := by sorry
