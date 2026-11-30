-- Prove2me | Theorems.hex_23.hex_83.Thm_GlobalTheory_GoodCharsCompare_label_unique
-- name    : GlobalTheory.GoodCharsCompare.label_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:45:33.179893+00:00
-- url     : https://prove2.me/theorems/2383e821-089d-4140-8d28-0f0ce4571e51
-- title:
--   Good Chars Compare: label unique
-- statement:
--   The Good Chars Compare construction uses the label unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L363-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L363-L370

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

theorem GlobalTheory.GoodCharsCompare.label_unique {ω : Fbar g →*₀ ℂ} (hω : Function.Injective ω) {θ : (ZMod g)ˣ → ℂ} {a a' : (ZMod g)ˣ}
    (h : IsTameLabel ω θ a) (h' : IsTameLabel ω θ a') : a = a' := by sorry
