-- Prove2me | Theorems.hex_45.hex_d3.Thm_GlobalTheory_T_lift_to_log_resolution_analytic
-- name    : GlobalTheory.T.lift_to_log_resolution_analytic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:15.243401+00:00
-- url     : https://prove2.me/theorems/45d359a3-4f68-41fc-8e37-c49634d794c5
-- title:
--   T: lift to log resolution analytic
-- statement:
--   The T construction uses the lift to log resolution analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftToLogResolutionAnalyticStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LiftToLogResolutionAnalyticStatement.lean#L8-L9

import Mathlib
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_66.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalyticStatement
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lift_to_log_resolution_analytic : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (D e : ℕ) (R : AnLogRes P J D), J = ⊤ → ∀ (V : Set (Fin e → ℂ)) (μ : (Fin e → ℂ) → (Σ k, ι k) → ℂ) (g : (Fin e → ℂ) → R.X), IsOpen V → (∀ q, AnalyticOnNhd ℂ (fun u => μ u q) V) → (∀ u ∈ V, SameOrbit (R.lift (g u) (g u)) (μ u)) → ContinuousOn g V ∧ ∀ k, AnalyticOnNhd ℂ (R.A.chart k ∘ g) (V ∩ g ⁻¹' (R.A.chart k).source) := by sorry
