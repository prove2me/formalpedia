-- Prove2me | Theorems.hex_2f.hex_17.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_adjK
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Rep.adjK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:16.21613+00:00
-- url     : https://prove2.me/theorems/2f177b74-47c7-59eb-817a-e65995265362
-- title:
--   Rep: adj K
-- statement:
--   The Rep construction uses the adj K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L359-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L359-L363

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Rep.adjK (h : Rep E) (a b : Ix p q) (x y : V) : ⟪Kc E a b x, y⟫_ℂ = ⟪x, Kc E b a y⟫_ℂ := by sorry
