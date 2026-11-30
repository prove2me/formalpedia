-- Prove2me | Theorems.hex_12.hex_65.Thm_GlobalTheory_GoodCharsCompare_pow_dg
-- name    : GlobalTheory.GoodCharsCompare.pow_dg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:48:24.489038+00:00
-- url     : https://prove2.me/theorems/1265fd6d-8afa-402a-b250-f8c4d06361d8
-- title:
--   Good Chars Compare: pow dg
-- statement:
--   The Good Chars Compare construction uses the pow dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L204-L206

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
open Polynomial
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.pow_dg {y : _root_.Formalism.CyclotomicNorms.Fbar g} (hy : y ≠ 0) :
    y ^ (g ^ _root_.GlobalTheory.GoodCharsCompare.dg y - 1) = 1 := by sorry
