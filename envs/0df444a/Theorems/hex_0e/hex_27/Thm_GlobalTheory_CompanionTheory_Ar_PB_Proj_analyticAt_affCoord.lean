-- Prove2me | Theorems.hex_0e.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_analyticAt_affCoord
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Proj.analyticAt_affCoord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:12.615692+00:00
-- url     : https://prove2.me/theorems/0e273b5d-e8c9-5b67-83d2-7ec2ed59b4f1
-- title:
--   Proj: analytic At aff Coord
-- statement:
--   The Proj construction uses the analytic At aff Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFunctorialHolomorphic.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionFunctorialHolomorphic.lean#L114-L120

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.Proj.analyticAt_affCoord {e : ℕ} {Z : Type*} [TopologicalSpace Z] (A : FinHolAtlas e Z)
    {U : Set Z} {f : Z → (Σ k, ι k) → ℂ} (hf : ∀ q, A.HoloOn U fun z => f z q) (j : Fin A.n)
    {w : Fin e → ℂ} (hw : w ∈ (A.chart j).target) (hU : (A.chart j).symm w ∈ U)
    (p : (k : K) → ι k) (hp : ∀ k, f ((A.chart j).symm w) ⟨k, p k⟩ ≠ 0) :
    AnalyticAt ℂ (fun w' => affCoord p (f ((A.chart j).symm w'))) w := by sorry
