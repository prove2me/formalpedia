-- Prove2me | Theorems.hex_01.hex_45.Thm_GlobalTheory_ModulusNorm_absNorm_condE
-- name    : GlobalTheory.ModulusNorm.absNorm_condE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:00.180842+00:00
-- url     : https://prove2.me/theorems/014588da-c4a6-5e2a-bf64-202a2126bdfe
-- title:
--   Modulus Norm: abs Norm cond E
-- statement:
--   The Modulus Norm construction uses the abs Norm cond E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormEqOfTwoOver.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormEqOfTwoOver.lean#L62-L67

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPlNeOfIsSplit
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormEqOfTwoOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.ModulusNorm
variable {D : D7}
variable {T : Type} {L : LevCh D T}

theorem GlobalTheory.ModulusNorm.absNorm_condE (P : Places L) : Ideal.absNorm (GlobalTheory.FunObj.SqNum.condE P) = GlobalTheory.FunObj.SqNum.levQ P := by sorry
