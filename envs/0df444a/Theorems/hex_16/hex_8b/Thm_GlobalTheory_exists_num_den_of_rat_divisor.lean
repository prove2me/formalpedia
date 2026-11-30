-- Prove2me | Theorems.hex_16.hex_8b.Thm_GlobalTheory_exists_num_den_of_rat_divisor
-- name    : GlobalTheory.exists_num_den_of_rat_divisor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:41.747536+00:00
-- url     : https://prove2.me/theorems/168b9773-e538-5b29-b6e0-78450e96dc07
-- title:
--   Global Theory: exists num den of rat divisor
-- statement:
--   The Global Theory construction uses the exists num den of rat divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L50-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrescribedValuationDifferenceElements.lean#L50-L118

import Mathlib
import Definitions.hex_0d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrescribedValuationDifferenceElements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain WithZero
open GlobalTheory

theorem GlobalTheory.exists_num_den_of_rat_divisor : ∀ (A : Type) [CommRing A] [IsDedekindDomain A] [Finite (ClassGroup A)] (S : Finset (Ideal A))
    (q : Ideal A → ℚ), ∃ (m : ℕ) (a b : A), 0 < m ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ →
      ∃ na nb : ℕ, a ∈ P ^ na ∧ a ∉ P ^ (na + 1) ∧ b ∈ P ^ nb ∧ b ∉ P ^ (nb + 1) ∧
        ((na : ℚ) - nb = (m : ℚ) * (if P ∈ S then q P else 0)) := by sorry
