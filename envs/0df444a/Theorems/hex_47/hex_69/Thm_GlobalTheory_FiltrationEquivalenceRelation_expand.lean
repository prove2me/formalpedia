-- Prove2me | Theorems.hex_47.hex_69.Thm_GlobalTheory_FiltrationEquivalenceRelation_expand
-- name    : GlobalTheory.FiltrationEquivalenceRelation.expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:35:08.460511+00:00
-- url     : https://prove2.me/theorems/4769065f-f0dc-5d58-b4b0-747560c9b729
-- title:
--   Filtration Equivalence Relation: expand
-- statement:
--   The Filtration Equivalence Relation construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L646-L657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L646-L657

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.expand (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) {c0 : ℝ}
    (hC : ∀ v ∈ U, CK E v = (c0 : ℂ) • v) (T : Module.End ℂ V) (x : V) :
    ∑ a, ∑ b, ‖π (T (Kc E a b x))‖ ^ 2 = c0 * ‖π (T x)‖ ^ 2 +
      2 * ∑ a, ∑ b, (⟪Kc E a b (π (T x)), π (T (Kc E a b x) - Kc E a b (T x))⟫_ℂ).re +
      ∑ a, ∑ b, ‖π (T (Kc E a b x) - Kc E a b (T x))‖ ^ 2 := by sorry
