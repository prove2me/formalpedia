-- Prove2me | Theorems.hex_3a.hex_33.Thm_CycSplitWork_char_eq_sum_irreducible
-- name    : CycSplitWork.char_eq_sum_irreducible
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:52.984746+00:00
-- url     : https://prove2.me/theorems/3a3331e4-b98e-42a8-a71c-6a59e06c8245
-- title:
--   Cyc Split Work: char eq sum irreducible
-- statement:
--   The Cyc Split Work construction uses the char eq sum irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L216-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean#L216-L223

import Mathlib
import Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CycSplitWork
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]

theorem CycSplitWork.char_eq_sum_irreducible {V : Type} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (σ : Representation L G V) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (τ : (i : Fin r) → Representation L G (Fin (d i) → L)),
      (∀ i, (τ i).IsIrreducible) ∧ ∀ g : G, σ.character g = ∑ i, (τ i).character g := by sorry
