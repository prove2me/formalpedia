-- Prove2me | Theorems.hex_06.hex_3a.Thm_GlobalTheory_CompanionTheory_Relay_cusp_weight_invariant_under_conjugation
-- name    : GlobalTheory.CompanionTheory.Relay.cusp_weight_invariant_under_conjugation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:28:46.725054+00:00
-- url     : https://prove2.me/theorems/063a0ffb-06e5-52ac-b4d5-b037bf902ac5
-- title:
--   Relay: cusp weight invariant under conjugation
-- statement:
--   The Relay construction uses the cusp weight invariant under conjugation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightInvariantUnderConjugation.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CuspWeightInvariantUnderConjugation.lean#L8-L9

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_a5.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeConjugateCusp
import Definitions.hex_b5.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightInvariantUnderConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.Relay.cusp_weight_invariant_under_conjugation : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)), IsCMFam σ → R.cuspW (fun τ => (starRingEnd ℂ).comp (σ τ)) = R.cuspW σ ∧ ∃ R' : RiemLat E g Λ, (∀ v, R'.P v = star (R.P v)) ∧ R'.Hm = R.Hm.map (starRingEnd ℂ) ∧ (∀ a x, R'.B a (star x) = star (R.B a x)) ∧ R'.cuspW (fun τ => (starRingEnd ℂ).comp (σ τ)) = R.cuspW σ := by sorry
