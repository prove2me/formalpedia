-- Prove2me | Theorems.hex_3e.hex_40.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_mul
-- name    : Formalism.MainNotions.LemmaBAlt.gl_action_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:55:47.980671+00:00
-- url     : https://prove2.me/theorems/3e40f358-a8b0-463a-8169-0331f9f9792e
-- title:
--   Lemma BAlt: gl action mul
-- statement:
--   The Lemma BAlt construction uses the gl action mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L649-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L649-L656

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
variable {R : Type*} [CommRing R] {N n : ℕ} (LL : Letters (Fin N))

theorem Formalism.MainNotions.LemmaBAlt.gl_action_mul (S : Set (Fin N)) (a b : Fin n) (u v : MvPolynomial (Fin N × Fin n) R) :
    glAct R LL S a b (u * v) = u * glAct R LL S a b v + v * glAct R LL S a b u := by sorry
