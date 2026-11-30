-- Prove2me | Theorems.hex_37.hex_14.Thm_GlobalTheory_SymNorm_exists_succ
-- name    : GlobalTheory.SymNorm.exists_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:45:27.568142+00:00
-- url     : https://prove2.me/theorems/37148d33-5685-5eff-9579-faa823fcdfee
-- title:
--   Sym Norm: exists succ
-- statement:
--   The Sym Norm construction uses the exists succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L24-L31

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}

theorem GlobalTheory.SymNorm.exists_succ {ρ κ : ℕ} (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (a : Fin n) (ha : 1 ≤ dp n ρ κ a.val) :
    ∃ q : Fin n, Prec ρ κ a.val q.val ∧ dp n ρ κ a.val ≤ dp n ρ κ q.val + 1 := by sorry
