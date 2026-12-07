-- Prove2me | Theorems.hex_35.hex_aa.Thm_GlobalTheory_UnivPullback_torsion_eq_univ
-- name    : GlobalTheory.UnivPullback.torsion_eq_univ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:31:09.450239+00:00
-- url     : https://prove2.me/theorems/35aa3ced-9e0d-5a07-bd76-04518ab38124
-- title:
--   Univ Pullback: torsion eq univ
-- statement:
--   The Univ Pullback construction uses the torsion eq univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFormUniversalFlatChern.lean#L121-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFormUniversalFlatChern.lean#L121-L175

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

theorem GlobalTheory.UnivPullback.torsion_eq_univ : Naturality → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (g : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ)
    (j : Fl g → Pt E g → ℂ) (m : Pt E g → ℝ), Convex ℝ B → IsDatum B τ (stdLat g) j m →
    ChernIsFlat B τ m → ∀ b ∈ B, ∀ (e : E) (T : Ext (1 + 1)),
    IsTorsionForm τ (stdLat g) j m ![e] b T →
    IsUnivTorsion g (symPart (τ b)) (fderiv ℂ (fun x => symPart (τ x)) b e) T := by sorry
