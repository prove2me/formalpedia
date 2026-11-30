-- Prove2me | Theorems.hex_3c.hex_19.Thm_GlobalTheory_GoodCharsCompare_root_ne_zero
-- name    : GlobalTheory.GoodCharsCompare.root_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:29.068667+00:00
-- url     : https://prove2.me/theorems/3c19d713-14a9-5f8c-b578-8f167a7fc807
-- title:
--   Good Chars Compare: root ne zero
-- statement:
--   The Good Chars Compare construction uses the root ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L285-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L285-L289

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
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
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GoodCharsCompare.root_ne_zero {s : Finset ℕ} {φ : ℕ → (ZMod g)[X]} (h0 : (∏ c ∈ s, φ c).coeff 0 ≠ 0) {c : ℕ} (hc : c ∈ s)
    (hm : (φ c).Monic) {x : Fbar g} (hx : x ∈ rootsBar (φ c)) : x ≠ 0 := by sorry
