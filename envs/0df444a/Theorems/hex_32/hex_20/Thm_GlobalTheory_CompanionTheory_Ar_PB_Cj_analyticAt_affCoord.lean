-- Prove2me | Theorems.hex_32.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_analyticAt_affCoord
-- name    : GlobalTheory.CompanionTheory.Ar.PB.Cj.analyticAt_affCoord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:15:22.465026+00:00
-- url     : https://prove2.me/theorems/3220eb5e-be82-42e2-a1d3-d7b21ee33495
-- title:
--   Cj: analytic At aff Coord
-- statement:
--   The Cj construction uses the analytic At aff Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationAntiholomorphicCharts.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConjugationAntiholomorphicCharts.lean#L34-L40

import Mathlib
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_ff.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOfImmersionCompositionStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e0.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugationAntiholomorphicCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Cj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.Cj.analyticAt_affCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → (Σ k, ι k) → ℂ} {a : E} (p : (k : K) → ι k)
    (hf : ∀ q, AnalyticAt ℂ (fun y => f y q) a) (h0 : ∀ k, f a ⟨k, p k⟩ ≠ 0) :
    AnalyticAt ℂ (fun y => affCoord p (f y)) a := by sorry
