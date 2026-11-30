-- Prove2me | solution 1 for PositivityTheory.Xgp.plurisubharmonic_charts.holoOn_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:33.424496+00:00
-- url     : https://prove2.me/submissions/ea85863e-714e-486c-973d-10a62cacc14d

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecompositionStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_8b.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundaryStatement
import Definitions.hex_8b.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LeviDiagonalOfIsPeriodChart
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJOneSelf
import Theorems.hex_a1.hex_82.Thm_PositivityTheory_Xgp_plurisubharmonic_charts_holoOn_mul
import Theorems.hex_91.hex_6c.Thm_PositivityTheory_Xgp_plurisubharmonic_charts_holoOn_const
import Theorems.hex_0d.hex_91.Thm_PositivityTheory_Xgp_plurisubharmonic_charts_holoOn_sum
import Theorems.hex_69.hex_cc.Thm_PositivityTheory_Xgp_plurisubharmonic_charts_holoOn_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.plurisubharmonic_charts
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace PositivityTheory.Xgp.plurisubharmonic_charts
theorem _root_.solution {σ : Type} [Fintype σ] [DecidableEq σ] {V : Set X} {m : X → Matrix σ σ ℂ}
    (h : ∀ a b, A.HoloOn V fun y => m y a b) : A.HoloOn V fun y => (m y).det := by
  simp only [Matrix.det_apply']
  exact holoOn_sum _ fun s => holoOn_mul (holoOn_const _ _) (holoOn_prod _ fun a => h _ _)
end PositivityTheory.Xgp.plurisubharmonic_charts
