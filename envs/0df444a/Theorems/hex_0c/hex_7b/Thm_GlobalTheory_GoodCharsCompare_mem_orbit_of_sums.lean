-- Prove2me | Theorems.hex_0c.hex_7b.Thm_GlobalTheory_GoodCharsCompare_mem_orbit_of_sums
-- name    : GlobalTheory.GoodCharsCompare.mem_orbit_of_sums
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:22.663246+00:00
-- url     : https://prove2.me/theorems/0c7bcabe-d06e-5cee-87cf-61797e08047b
-- title:
--   Good Chars Compare: mem orbit of sums
-- statement:
--   The Good Chars Compare construction uses the mem orbit of sums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L489-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitDegreeOverPrimeFieldFbar.lean#L489-L528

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

theorem GlobalTheory.GoodCharsCompare.mem_orbit_of_sums {z w : ℂ} {d : ℕ} (hd : 0 < d)
    (h : ∀ m : ℕ, ∑ i ∈ Finset.range d, z ^ (m * g ^ i) = ∑ i ∈ Finset.range d, w ^ (m * g ^ i)) :
    ∃ j, w = z ^ g ^ j := by sorry
