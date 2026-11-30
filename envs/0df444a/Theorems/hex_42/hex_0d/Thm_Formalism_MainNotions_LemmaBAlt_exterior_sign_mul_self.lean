-- Prove2me | Theorems.hex_42.hex_0d.Thm_Formalism_MainNotions_LemmaBAlt_exterior_sign_mul_self
-- name    : Formalism.MainNotions.LemmaBAlt.exterior_sign_mul_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:50:56.907154+00:00
-- url     : https://prove2.me/theorems/420d2442-6807-5c12-9fbe-52d6797156f6
-- title:
--   Lemma BAlt: exterior sign mul self
-- statement:
--   The Lemma BAlt construction uses the exterior sign mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L454-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L454-L455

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

theorem Formalism.MainNotions.LemmaBAlt.exterior_sign_mul_self (J : Finset (Fin n)) (m : Fin n) : exteriorSign P J m * exteriorSign P J m = 1 := by sorry
