-- Prove2me | Theorems.hex_12.hex_12.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_adjN
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Rep.adjN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:37:43.021139+00:00
-- url     : https://prove2.me/theorems/1212530f-7daa-4dd7-b0b5-20bcd2d32eca
-- title:
--   Rep: adj N
-- statement:
--   The Rep construction uses the adj N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L365-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L365-L369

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
variable {E : Ix p q → Ix p q → Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.Rep.adjN (h : Rep E) (a b : Ix p q) (x y : V) : ⟪Nc E a b x, y⟫_ℂ = -⟪x, Nc E b a y⟫_ℂ := by sorry
