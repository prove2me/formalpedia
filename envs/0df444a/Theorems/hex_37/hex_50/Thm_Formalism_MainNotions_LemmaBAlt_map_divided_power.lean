-- Prove2me | Theorems.hex_37.hex_50.Thm_Formalism_MainNotions_LemmaBAlt_map_divided_power
-- name    : Formalism.MainNotions.LemmaBAlt.map_divided_power
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:35.212433+00:00
-- url     : https://prove2.me/theorems/37502b43-7572-5081-af57-8c297f050ac6
-- title:
--   Lemma BAlt: map divided power
-- statement:
--   The Lemma BAlt construction uses the map divided power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L425-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L425-L432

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

theorem Formalism.MainNotions.LemmaBAlt.map_divided_power {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type*} [Fintype ι] {n : ℕ}
    (LL : Letters ι) (S : Set ι) (a b : Fin n) (k : ℕ) (G : MvPolynomial (ι × Fin n) R) :
    MvPolynomial.map φ (divPow R LL S a b k G) = divPow R' LL S a b k (MvPolynomial.map φ G) := by sorry
