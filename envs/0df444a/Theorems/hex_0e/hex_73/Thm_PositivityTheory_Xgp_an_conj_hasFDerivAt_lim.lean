-- Prove2me | Theorems.hex_0e.hex_73.Thm_PositivityTheory_Xgp_an_conj_hasFDerivAt_lim
-- name    : PositivityTheory.Xgp.an_conj.hasFDerivAt_lim
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:25.227776+00:00
-- url     : https://prove2.me/theorems/0e73035b-527d-5de5-9844-475b5cb2f36c
-- title:
--   an conj: has FDeriv At lim
-- statement:
--   The an conj construction uses the has FDeriv At lim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XAnConj.lean#L113-L125

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.Xgp.an_conj.hasFDerivAt_lim {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : ℝ → E → F} {g : E → F} {g' : E → E →L[ℝ] F}
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, DifferentiableAt ℝ (f t) z)
    (h0 : TendstoLocallyUniformlyOn f g (𝓝[>] 0) U)
    (h1 : TendstoLocallyUniformlyOn (fun t => fderiv ℝ (f t)) g' (𝓝[>] 0) U) {z : E} (hz : z ∈ U) :
    HasFDerivAt g (g' z) z := by sorry
