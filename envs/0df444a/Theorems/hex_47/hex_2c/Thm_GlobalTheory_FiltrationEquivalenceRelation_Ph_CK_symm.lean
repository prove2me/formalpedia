-- Prove2me | Theorems.hex_47.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_CK_symm
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Ph_CK_symm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:17.093225+00:00
-- url     : https://prove2.me/theorems/472cf260-741d-5c4f-90c2-1033891511de
-- title:
--   Filtration Equivalence Relation: Ph CK symm
-- statement:
--   The Filtration Equivalence Relation construction uses the Ph CK symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L724-L727
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L724-L727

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Ph_CK_symm (h : Rep E) (hU : KSt E U) (hπ : IsPr π U) (k : ℕ) (x y : V) :
    ⟪Ph E π k x, Ph E π k (CK E y)⟫_ℂ = ⟪Ph E π k (CK E x), Ph E π k y⟫_ℂ := by sorry
