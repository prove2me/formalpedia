-- Prove2me | Theorems.hex_08.hex_ac.Thm_GlobalTheory_conjInvariant_sum_zero_eq_sum_log_units
-- name    : GlobalTheory.conjInvariant_sum_zero_eq_sum_log_units
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:37.168106+00:00
-- url     : https://prove2.me/theorems/08ace662-59bb-4436-9f63-42f1da58bf5a
-- title:
--   Global Theory: conj Invariant sum zero eq sum log units
-- statement:
--   The Global Theory construction uses the conj Invariant sum zero eq sum log units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogSpanTraceZero.lean#L6-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogSpanTraceZero.lean#L6-L84

import Mathlib
import Definitions.hex_bc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open GlobalTheory

theorem GlobalTheory.conjInvariant_sum_zero_eq_sum_log_units (F : Type) [Field F] [NumberField F]
    (c : (F →+* ℂ) → ℝ) (hc : ∀ σ, c ((starRingEnd ℂ).comp σ) = c σ) (hs : ∑ σ, c σ = 0) :
    ∃ (m : ℕ) (u : Fin m → (𝓞 F)ˣ) (r : Fin m → ℝ), ∀ σ,
      c σ = ∑ j, r j * Real.log (‖σ ((u j : 𝓞 F) : F)‖ ^ 2) := by sorry
