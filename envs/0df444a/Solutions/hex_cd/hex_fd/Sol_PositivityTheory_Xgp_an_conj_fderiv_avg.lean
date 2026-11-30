-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.fderiv_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:23.591337+00:00
-- url     : https://prove2.me/submissions/7c9c66eb-ee1a-4459-a316-b8ba2550c3fc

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
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f g h : E → F} (hf : ∀ y ∈ U, DifferentiableAt ℝ f y)
    (hg : ∀ y ∈ U, DifferentiableAt ℝ g y) (he : ∀ y ∈ U, h y = (1 / 2 : ℝ) • (f y + g y)) :
    ∀ y ∈ U, fderiv ℝ h y = (1 / 2 : ℝ) • (fderiv ℝ f y + fderiv ℝ g y) := by
  intro y hy
  have hev : h =ᶠ[𝓝 y] fun z => (1 / 2 : ℝ) • (f z + g z) := Filter.mem_of_superset (hU.mem_nhds hy) he
  rw [hev.fderiv_eq]
  exact (((hf y hy).hasFDerivAt.add (hg y hy).hasFDerivAt).const_smul (1 / 2 : ℝ)).fderiv
end PositivityTheory.Xgp.an_conj
