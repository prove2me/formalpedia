-- Prove2me | Theorems.hex_47.hex_ff.Thm_GlobalTheory_GoodCharsCompare_label_iff
-- name    : GlobalTheory.GoodCharsCompare.label_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:18.01821+00:00
-- url     : https://prove2.me/theorems/47ffeb56-c50f-5d1e-b601-3385ac4eb952
-- title:
--   Good Chars Compare: label iff
-- statement:
--   The Good Chars Compare construction uses the label iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L352-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L352-L361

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

theorem GlobalTheory.GoodCharsCompare.label_iff {ι : (Fbar g)ˣ →* ℂˣ} {ω : Fbar g →*₀ ℂ} (he : Ext ι ω) (θ : (ZMod g)ˣ → ℂ) (a : (ZMod g)ˣ) :
    IsCharLabel ι θ a ↔ IsTameLabel ω θ a := by sorry
