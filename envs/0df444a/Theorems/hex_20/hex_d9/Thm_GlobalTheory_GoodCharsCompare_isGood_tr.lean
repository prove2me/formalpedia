-- Prove2me | Theorems.hex_20.hex_d9.Thm_GlobalTheory_GoodCharsCompare_isGood_tr
-- name    : GlobalTheory.GoodCharsCompare.isGood_tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:10.38134+00:00
-- url     : https://prove2.me/theorems/20d96670-12ae-5561-8507-cbad897f4519
-- title:
--   Good Chars Compare: is Good tr
-- statement:
--   The Good Chars Compare construction uses the is Good tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L225-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalCharacterFormula.lean#L225-L265

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.GoodCharsCompare.isGood_tr {N : ℕ} {P J : Type} (β : P → Fbar g ≃* Fbar g) {f f' : P → (ZMod g)[X]} {χ χ' : P → J → (ZMod g)ˣ}
    (h : ∀ v, Tr (β v) (f v) (f' v))
    (hχ : ∀ v j, algebraMap (ZMod g) (Fbar g) (χ' v j) = β v (algebraMap (ZMod g) (Fbar g) (χ v j)))
    (H : IsGood N g f χ) : IsGood N g f' χ' := by sorry
