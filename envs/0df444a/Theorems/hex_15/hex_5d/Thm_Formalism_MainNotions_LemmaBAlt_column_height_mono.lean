-- Prove2me | Theorems.hex_15.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_column_height_mono
-- name    : Formalism.MainNotions.LemmaBAlt.column_height_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:54:10.148501+00:00
-- url     : https://prove2.me/theorems/155d40e4-c7ce-58fd-bd2b-5d76c4b5fa18
-- title:
--   Lemma BAlt: column height mono
-- statement:
--   The Lemma BAlt construction uses the column height mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L699-L703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L699-L703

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

theorem Formalism.MainNotions.LemmaBAlt.column_height_mono {nu mu : Fin n → ℤ} (h : ∀ a, nu a ≤ mu a) (c : ℤ) : colH nu c ≤ colH mu c := by sorry
