-- Prove2me | Theorems.hex_35.hex_44.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_of_Ord
-- name    : Formalism.MainNotions.LemmaBAlt.B2.cmp_of_Ord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T06:52:42.130324+00:00
-- url     : https://prove2.me/theorems/35441a40-8217-5dd4-936f-933bf61a6cc1
-- title:
--   B2: cmp of Ord
-- statement:
--   The B2 construction uses the cmp of Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L138-L145

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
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
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] (wv : σ → ℕ)
variable {wv}

theorem Formalism.MainNotions.LemmaBAlt.B2.cmp_of_Ord {b o : ℕ} {f : MvPolynomial σ R} (h : Ord wv b f) (ho : o < b) :
    weightedHomogeneousComponent wv o f = 0 := by sorry
