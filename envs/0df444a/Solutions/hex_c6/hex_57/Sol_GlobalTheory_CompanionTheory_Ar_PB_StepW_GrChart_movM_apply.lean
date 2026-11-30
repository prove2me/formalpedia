-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.movM_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:09:00.810689+00:00
-- url     : https://prove2.me/submissions/e63d3837-fbeb-4768-b172-54d5ab08be11

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution (R : Finset (Fin N)) {e : Fin m → Fin N} (he : Function.Injective e)
    (ε : Fin N → Fin m → ℂ) (u : Finset (Fin N) → ℂ) {r : Fin N} (hr : r ∈ R) (s : Fin m) :
    movM R e ε u r (e s) = ε r s * u (rowsOf e r s) := by
  simp [movM, hr, he.eq_iff]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
