-- Prove2me | Theorems.hex_15.hex_b3.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_pow_eq_factorial_smul
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_pow_eq_factorial_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:16:15.702712+00:00
-- url     : https://prove2.me/theorems/15b3ee33-5e4a-5a7b-99d1-5964731da67c
-- title:
--   Lemma BAlt: gl action pow eq factorial smul
-- statement:
--   The Lemma BAlt construction uses the gl action pow eq factorial smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L351-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L351-L357

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.gl_action_pow_eq_factorial_smul (LL : Letters ι) (S : Set ι) (a b : Fin n) (hab : a ≠ b) (k : ℕ) :
    (glAct R LL S a b : Module.End R (MvPolynomial (ι × Fin n) R)) ^ k = k.factorial • divPow R LL S a b k := by sorry
