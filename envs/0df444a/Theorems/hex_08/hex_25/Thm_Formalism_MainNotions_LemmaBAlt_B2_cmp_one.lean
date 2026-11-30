-- Prove2me | Theorems.hex_08.hex_25.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_one
-- name    : Formalism.MainNotions.LemmaBAlt.B2.cmp_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:14:09.343702+00:00
-- url     : https://prove2.me/theorems/0825d725-6588-5f0b-9bea-3c72c9baa562
-- title:
--   B2: cmp one
-- statement:
--   The B2 construction uses the cmp one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L334-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L334-L342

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
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.cmp_one : weightedHomogeneousComponent wv 0 (1 : MvPolynomial σ R) = 1 := by sorry
