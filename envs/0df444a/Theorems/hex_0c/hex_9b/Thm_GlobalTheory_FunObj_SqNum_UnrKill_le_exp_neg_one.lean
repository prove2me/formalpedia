-- Prove2me | Theorems.hex_0c.hex_9b.Thm_GlobalTheory_FunObj_SqNum_UnrKill_le_exp_neg_one
-- name    : GlobalTheory.FunObj.SqNum.UnrKill.le_exp_neg_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:56:06.256796+00:00
-- url     : https://prove2.me/theorems/0c9bc18b-9b9d-55a7-a5a7-c73f66513e44
-- title:
--   Unr Kill: le exp neg one
-- statement:
--   The Unr Kill construction uses the le exp neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterNonInertBoundedLevelKillsUnits.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterNonInertBoundedLevelKillsUnits.lean#L32-L38

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterNonInertBoundedLevelKillsUnits
import Theorems.hex_6e.hex_a9.Thm_GlobalTheory_Mem_KerDet_le_exp_neg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.FunObj.SqNum.UnrKill
open GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.FunObj.SqNum.UnrKill.le_exp_neg_one {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by sorry
