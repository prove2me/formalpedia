-- Prove2me | Theorems.hex_21.hex_e3.Thm_GlobalTheory_DualWeyl_rowDeg_dominated_of_mem_nabla
-- name    : GlobalTheory.DualWeyl.rowDeg_dominated_of_mem_nabla
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:11.468054+00:00
-- url     : https://prove2.me/theorems/21e34b1e-a171-506f-a80d-dbf0b4d8a2d0
-- title:
--   Dual Weyl: row Deg dominated of mem nabla
-- statement:
--   The Dual Weyl construction uses the row Deg dominated of mem nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeight.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylEqEvalAtOneSmulExtremalOfRowWeight.lean#L8-L32

import Mathlib
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DualWeyl MvPolynomial NumberField Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.DualWeyl

theorem GlobalTheory.DualWeyl.rowDeg_dominated_of_mem_nabla {K : Type} [Field K] {N : ℕ} (la : Fin N → ℕ) (f : Pol N K)
    (hf : f ∈ nabla la K) : ∀ m ∈ f.support,
      (∀ k : ℕ, (∑ a : Fin N with a.val < k, rowDeg m a) ≤ ∑ t : Fin N with t.val < k, la t) ∧
      ∑ a : Fin N, rowDeg m a = ∑ t : Fin N, la t := by sorry
