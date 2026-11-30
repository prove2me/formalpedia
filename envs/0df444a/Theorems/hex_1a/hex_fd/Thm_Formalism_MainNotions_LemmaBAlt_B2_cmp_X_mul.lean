-- Prove2me | Theorems.hex_1a.hex_fd.Thm_Formalism_MainNotions_LemmaBAlt_B2_cmp_X_mul
-- name    : Formalism.MainNotions.LemmaBAlt.B2.cmp_X_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:14:11.44941+00:00
-- url     : https://prove2.me/theorems/1afdaaf0-610f-5f80-9e61-16631c9464a1
-- title:
--   B2: cmp X mul
-- statement:
--   The B2 construction uses the cmp X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L147-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L147-L158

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

theorem Formalism.MainNotions.LemmaBAlt.B2.cmp_X_mul (o : ℕ) (v : σ) (f : MvPolynomial σ R) :
    weightedHomogeneousComponent wv (wv v + o) (X v * f) = X v * weightedHomogeneousComponent wv o f := by sorry
