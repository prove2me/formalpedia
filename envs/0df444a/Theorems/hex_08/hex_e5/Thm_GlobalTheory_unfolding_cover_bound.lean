-- Prove2me | Theorems.hex_08.hex_e5.Thm_GlobalTheory_unfolding_cover_bound
-- name    : GlobalTheory.unfolding_cover_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:43:00.070521+00:00
-- url     : https://prove2.me/theorems/08e53c1d-c0f8-43dd-ab12-db7c2cec66bd
-- title:
--   Global Theory: unfolding cover bound
-- statement:
--   The Global Theory construction uses the unfolding cover bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralUnfoldingLeOfTranslateCover.lean#L6-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LintegralUnfoldingLeOfTranslateCover.lean#L6-L78

import Mathlib
import Definitions.hex_37.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralUnfoldingLeOfTranslateCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.unfolding_cover_bound (G H : Type) [Group G] [Group H] [MeasurableSpace H] [MeasurableMul H]
    (μ : Measure H) [μ.IsMulLeftInvariant] (ι : H →* G) (hι : Function.Injective ι)
    (Γ : Subgroup G) [Countable Γ] (Kc : Set H)
    (hK : ∀ h, ∃ δ ∈ Γ.comap ι, δ * h ∈ Kc) (F : G → ENNReal)
    (hF : ∀ γ : G, Measurable fun h => F (γ * ι h)) :
    ∑' q : Γ ⧸ ι.range.subgroupOf Γ, ∫⁻ h, F ((q.out : Γ) * ι h) ∂μ
      ≤ ∫⁻ h in Kc, ∑' γ : Γ, F (γ * ι h) ∂μ := by sorry
