-- Prove2me | Theorems.hex_33.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_commutator_wedge
-- name    : Formalism.MainNotions.LemmaBAlt.commutator_wedge
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:19:08.645763+00:00
-- url     : https://prove2.me/theorems/33117c44-952f-4c33-82a8-5cc28a3e0f88
-- title:
--   Lemma BAlt: commutator wedge
-- statement:
--   The Lemma BAlt construction uses the commutator wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L553-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L553-L566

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

theorem Formalism.MainNotions.LemmaBAlt.commutator_wedge (a b m : Fin n) :
    (exteriorWedge P b * exteriorContraction P a) * exteriorWedge P m - exteriorWedge P m * (exteriorWedge P b * exteriorContraction P a) = if a = m then exteriorWedge P b else 0 := by sorry
