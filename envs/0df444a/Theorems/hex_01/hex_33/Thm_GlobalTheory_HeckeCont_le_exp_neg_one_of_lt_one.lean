-- Prove2me | Theorems.hex_01.hex_33.Thm_GlobalTheory_HeckeCont_le_exp_neg_one_of_lt_one
-- name    : GlobalTheory.HeckeCont.le_exp_neg_one_of_lt_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:57:33.945068+00:00
-- url     : https://prove2.me/theorems/0133c5ca-43bf-5995-aeb9-ee33dc4abd57
-- title:
--   Hecke Cont: le exp neg one of lt one
-- statement:
--   The Hecke Cont construction uses the le exp neg one of lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceHeckeCharacterBoundedLevelTrivia.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCongruenceHeckeCharacterBoundedLevelTrivia.lean#L16-L22

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_80.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceHeckeCharacterBoundedLevelTrivia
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
open GlobalTheory GlobalTheory.HeckeCont
open Formalism.L2.Host GlobalTheory.Mem.Col2.SplitChar

theorem GlobalTheory.HeckeCont.le_exp_neg_one_of_lt_one {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1 : ℤ) := by sorry
