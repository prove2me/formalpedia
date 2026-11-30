-- Prove2me | Theorems.hex_1d.hex_eb.Thm_UpperTheory_V_B5_linearIndependent_characters_on_quotientReps
-- name    : UpperTheory.V.B5.linearIndependent_characters_on_quotientReps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:15:40.305354+00:00
-- url     : https://prove2.me/theorems/1deb0ad1-bc70-41c6-931a-d19b6e15e05a
-- title:
--   B5: linear Independent characters on quotient Reps
-- statement:
--   The B5 construction uses the linear Independent characters on quotient Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/LinearIndependentCharactersOnQuotientReps.lean#L5-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/LinearIndependentCharactersOnQuotientReps.lean#L5-L31

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_23.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_LinearIndependentCharactersOnQuotientReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.linearIndependent_characters_on_quotientReps :
    ∀ {Ω : Type} [Field Ω] {Γ : Type} [CommGroup Γ] (c : Γ) (ε : ℤ), c * c = 1 → LinearIndependent Ω (fun χ : Ch Ω c ε => fun i : Qc c => ((χ.1 (rep i) : Ωˣ) : Ω)) := by sorry
