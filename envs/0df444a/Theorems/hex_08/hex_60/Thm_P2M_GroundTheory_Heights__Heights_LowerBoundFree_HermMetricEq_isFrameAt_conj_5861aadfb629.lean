-- Prove2me | Theorems.hex_08.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_conj_5861aadfb629
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_conj_5861aadfb629
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:33:32.869429+00:00
-- url     : https://prove2.me/theorems/08608f5e-f851-5b23-8567-c63557e7b925
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Frame At conj 5861aadfb629: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Frame At conj 5861aadfb629
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Frame At conj 5861aadfb629 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Frame At conj 5861aadfb629 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L185-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L185-L194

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_conj_5861aadfb629 {W : ChartBundle ℤ (segreCoord y) N E} {b : Fin N → E}
    (hb : IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W z b) :
    IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W (fun p => starRingEnd ℂ (z p)) b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«isFrameAt_conj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_conj_5861aadfb629
