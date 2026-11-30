-- Prove2me | Theorems.hex_19.hex_63.Thm_GlobalTheory_FiltrationEquivalenceRelation_mem_orth_succ
-- name    : GlobalTheory.FiltrationEquivalenceRelation.mem_orth_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:17:48.053159+00:00
-- url     : https://prove2.me/theorems/19631eda-5d07-4417-b993-942182924fbc
-- title:
--   Filtration Equivalence Relation: mem orth succ
-- statement:
--   The Filtration Equivalence Relation construction uses the mem orth succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L521-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L521-L539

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

theorem GlobalTheory.FiltrationEquivalenceRelation.mem_orth_succ (h : Rep E) (hπ : IsPr π U) {k : ℕ} {x : V} :
    x ∈ (Fil E U (k + 1))ᗮ ↔ π x = 0 ∧ ∀ a b, Nc E a b x ∈ (Fil E U k)ᗮ := by sorry
