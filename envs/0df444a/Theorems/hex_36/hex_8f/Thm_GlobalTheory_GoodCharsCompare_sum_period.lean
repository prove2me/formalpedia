-- Prove2me | Theorems.hex_36.hex_8f.Thm_GlobalTheory_GoodCharsCompare_sum_period
-- name    : GlobalTheory.GoodCharsCompare.sum_period
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:49:35.683704+00:00
-- url     : https://prove2.me/theorems/368f280b-e882-5cb7-9d90-622bb4628236
-- title:
--   Good Chars Compare: sum period
-- statement:
--   The Good Chars Compare construction uses the sum period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L472-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L472-L482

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

theorem GlobalTheory.GoodCharsCompare.sum_period {z : ℂ} {m e : ℕ} (h : z ^ (m * g ^ e) = z ^ m) (k : ℕ) :
    ∑ i ∈ Finset.range (e * k), z ^ (m * g ^ i) = k * ∑ i ∈ Finset.range e, z ^ (m * g ^ i) := by sorry
