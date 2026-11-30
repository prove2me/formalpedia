-- Prove2me | Theorems.hex_38.hex_93.Thm_Formalism_MainNotions_LemmaBAlt_exterior_wedge_apply
-- name    : Formalism.MainNotions.LemmaBAlt.exterior_wedge_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:50:12.141737+00:00
-- url     : https://prove2.me/theorems/38939391-f0c2-4ef8-9975-66911c03f138
-- title:
--   Lemma BAlt: exterior wedge apply
-- statement:
--   The Lemma BAlt construction uses the exterior wedge apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L489-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L489-L490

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

theorem Formalism.MainNotions.LemmaBAlt.exterior_wedge_apply (m : Fin n) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    exteriorWedge P m K J = if m ∈ J then exteriorSign P J m * K (J.erase m) else 0 := by sorry
