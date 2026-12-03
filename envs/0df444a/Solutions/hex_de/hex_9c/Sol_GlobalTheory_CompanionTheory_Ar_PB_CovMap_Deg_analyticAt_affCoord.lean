-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.analyticAt_affCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:32:11.171269+00:00
-- url     : https://prove2.me/submissions/7bc6e595-6141-4669-b38c-bdbc3e3eaa97

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → (Σ k, ι k) → ℂ} {u : E} (hF : AnalyticAt ℂ F u) (p : (k : K) → ι k)
    (hp : ∀ k, F u ⟨k, p k⟩ ≠ 0) : AnalyticAt ℂ (fun v => affCoord p (F v)) u := by
  have hc : ∀ q, AnalyticAt ℂ (fun v => F v q) u := analyticAt_pi_iff.1 hF
  refine analyticAt_pi_iff.2 fun q => ?_
  exact (hc q).div (hc ⟨q.1, p q.1⟩) (hp q.1)
end GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
