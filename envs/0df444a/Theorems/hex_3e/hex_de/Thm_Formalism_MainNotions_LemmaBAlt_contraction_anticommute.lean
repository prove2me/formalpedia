-- Prove2me | Theorems.hex_3e.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_contraction_anticommute
-- name    : Formalism.MainNotions.LemmaBAlt.contraction_anticommute
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:22:04.787052+00:00
-- url     : https://prove2.me/theorems/3edebdba-49ec-4780-be40-fc46e0ece368
-- title:
--   Lemma BAlt: contraction anticommute
-- statement:
--   The Lemma BAlt construction uses the contraction anticommute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L539-L551
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L539-L551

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

theorem Formalism.MainNotions.LemmaBAlt.contraction_anticommute (a b : Fin n) : exteriorContraction P a * exteriorContraction P b = -(exteriorContraction P b * exteriorContraction P a) := by sorry
