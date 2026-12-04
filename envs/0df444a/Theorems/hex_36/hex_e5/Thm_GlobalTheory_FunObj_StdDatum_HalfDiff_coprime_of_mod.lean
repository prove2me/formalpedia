-- Prove2me | Theorems.hex_36.hex_e5.Thm_GlobalTheory_FunObj_StdDatum_HalfDiff_coprime_of_mod
-- name    : GlobalTheory.FunObj.StdDatum.HalfDiff.coprime_of_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:02.875947+00:00
-- url     : https://prove2.me/theorems/36e52885-9af3-5b4f-8962-568b9f09b42a
-- title:
--   Half Diff: coprime of mod
-- statement:
--   The Half Diff construction uses the coprime of mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CondEIsCoprimeHalfDifferent.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CondEIsCoprimeHalfDifferent.lean#L25-L27

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_dc.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CondEIsCoprimeHalfDifferent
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
open Formalism.MainNotions
open GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.HalfDiff

theorem GlobalTheory.FunObj.StdDatum.HalfDiff.coprime_of_mod {a b m : ℕ} (h : a % m = 1) (hb : b ∣ m) : Nat.Coprime a b := by sorry
