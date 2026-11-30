-- Prove2me | Theorems.hex_44.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:39.706731+00:00
-- url     : https://prove2.me/theorems/440a019b-4f39-51cd-8e6f-4c25ef35823d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually in Frame Domain 80d5c9e6a442: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually in Frame Dom
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually in Frame Domain 80d5c9e6a442 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually in Frame Domain 80d5c9e6a442 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L216-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L216-L231

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442 {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ} {w : Fin m → ℂ}
    (hγ : ContinuousAt γ w) {c : (k : K) → ι k} {f : Ω} (hd : InFrameDomain y c f (γ w)) :
    ∀ᶠ w' in 𝓝 w, InFrameDomain y c f (γ w') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«eventually_inFrameDomain» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
