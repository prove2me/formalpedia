-- Prove2me | Theorems.hex_32.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_patchmap
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.patchmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:14:09.15313+00:00
-- url     : https://prove2.me/theorems/32d8c7f8-370e-4984-b205-8ac2136b34dd
-- title:
--   Grad Loc: patchmap
-- statement:
--   The Grad Loc construction uses the patchmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagGapHolomorphicPullbackFourth.lean#L15-L33

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.patchmap : ∀ (e n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas e X) (B B' : FinHolAtlas n Y) (pr : X → Y), HoloMap A B pr → B.Compatible B' → ∀ (i : Fin A.n) (k : Fin B'.n) (x₀ : X), x₀ ∈ (A.chart i).source → pr x₀ ∈ (B'.chart k).source → AnalyticAt ℂ (B'.chart k ∘ pr ∘ (A.chart i).symm) (A.chart i x₀) := by sorry
