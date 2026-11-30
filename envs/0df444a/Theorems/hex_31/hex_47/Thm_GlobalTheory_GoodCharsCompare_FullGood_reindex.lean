-- Prove2me | Theorems.hex_31.hex_47.Thm_GlobalTheory_GoodCharsCompare_FullGood_reindex
-- name    : GlobalTheory.GoodCharsCompare.FullGood.reindex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:55.117036+00:00
-- url     : https://prove2.me/theorems/3147d362-a5f1-520a-8b4b-4b7dac0b0168
-- title:
--   Full Good: reindex
-- statement:
--   The Full Good construction uses the reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L68-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFamilyOfRealised.lean#L68-L76

import Mathlib
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_57.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFamilyOfRealised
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
open Polynomial NumberField Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues Formalism.MainNotions.PrimeDegreeVariant
variable {g : ℕ} [Fact g.Prime] {P : Type} {r m : ℕ}

theorem GlobalTheory.GoodCharsCompare.FullGood.reindex {P' : Type} (e : P' ≃ P) {ω : P → Fbar g →*₀ ℂ} {η : P → Fin m → (ZMod g)ˣ → ℂ}
    {τ : P → GL (Fin r) (ZMod g) → ℂ} (h : FullGood ω η τ) :
    FullGood (fun v => ω (e v)) (fun v => η (e v)) (fun v => τ (e v)) := by sorry
