-- Prove2me | Theorems.hex_0d.hex_ce.Thm_GlobalTheory_PsChar_IsPsChar_apply_eq_zero_of_pow
-- name    : GlobalTheory.PsChar.IsPsChar.apply_eq_zero_of_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:24.424869+00:00
-- url     : https://prove2.me/theorems/0dceef7b-676c-4b4a-946e-e566e992aab2
-- title:
--   Is Ps Char: apply eq zero of pow
-- statement:
--   The Is Ps Char construction uses the apply eq zero of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L32-L37

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_6b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.IsPsChar.apply_eq_zero_of_pow {M A : Type*} [Monoid M] [CommRing A] [IsReduced A] {d : ℕ} {T : M → A}
    (hT : IsPsChar d T) (y : M) (hy : ∀ m, 2 ≤ m → T (y ^ m) = 0) : T y = 0 := by sorry
