-- Prove2me | Theorems.hex_22.hex_a9.Thm_GlobalTheory_AlgebraicIntegerNormBound_main
-- name    : GlobalTheory.AlgebraicIntegerNormBound.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:37:53.992735+00:00
-- url     : https://prove2.me/theorems/22a906f2-dec5-5720-99a7-81e7d89c4a2d
-- title:
--   Algebraic Integer Norm Bound: main
-- statement:
--   The Algebraic Integer Norm Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsBis.lean#L5-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsBis.lean#L5-L17

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraicIntegerNormBound

theorem GlobalTheory.AlgebraicIntegerNormBound.main : ∀ {A : Type} [inst : CommRing A] [IsDedekindDomain A] {Q : Ideal A} [Ideal.IsPrime Q], Q ≠ ⊥ → ∀ {π : A}, π ∈ Q → π ∉ Q ^ (2 : ℕ) → ∀ (m : ℕ), π ^ m ∉ Q ^ (m + (1 : ℕ)) := by sorry
