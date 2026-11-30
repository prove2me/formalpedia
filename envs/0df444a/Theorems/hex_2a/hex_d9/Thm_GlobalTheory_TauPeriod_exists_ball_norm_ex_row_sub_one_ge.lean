-- Prove2me | Theorems.hex_2a.hex_d9.Thm_GlobalTheory_TauPeriod_exists_ball_norm_ex_row_sub_one_ge
-- name    : GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:02.585525+00:00
-- url     : https://prove2.me/theorems/2ad9de59-82bc-4987-9900-b36950260b85
-- title:
--   Tau Period: exists ball norm ex row sub one ge
-- statement:
--   The Tau Period construction uses the exists ball norm ex row sub one ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L79-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L79-L157

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.exists_ball_norm_ex_row_sub_one_ge : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g : ℕ} {U : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap U τ → ∀ b₀ ∈ U, ∃ r > 0, Metric.closedBall b₀ r ⊆ U ∧ ∃ δ > 0,
      ∀ n : Fin g → ℤ, n ≠ 0 → ∃ k : Fin g, ∀ b ∈ Metric.closedBall b₀ r,
        δ ≤ ‖ex n (per (τ b) (Pi.single (Sum.inl k) 1)) - 1‖ := by sorry
