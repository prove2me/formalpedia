-- Prove2me | Theorems.hex_28.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_exterior_sign_insert
-- name    : Formalism.MainNotions.LemmaBAlt.exterior_sign_insert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:04:08.307253+00:00
-- url     : https://prove2.me/theorems/289a7b37-81b9-5590-a71d-67684e7f648c
-- title:
--   Lemma BAlt: exterior sign insert
-- statement:
--   The Lemma BAlt construction uses the exterior sign insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L469-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L469-L477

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
variable {n : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.exterior_sign_insert (a b : Fin n) (J : Finset (Fin n)) :
    exteriorSign P (insert a J) b = (if a ∉ J ∧ b < a then -1 else 1) * exteriorSign P J b := by sorry
