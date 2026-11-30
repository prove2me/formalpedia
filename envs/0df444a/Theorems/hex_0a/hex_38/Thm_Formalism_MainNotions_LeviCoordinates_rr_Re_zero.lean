-- Prove2me | Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_LeviCoordinates_rr_Re_zero
-- name    : Formalism.MainNotions.LeviCoordinates.rr_Re_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:23:50.683907+00:00
-- url     : https://prove2.me/theorems/0a383b02-5489-5747-a464-81b56b4a69cb
-- title:
--   Levi Coordinates: rr Re zero
-- statement:
--   The Levi Coordinates construction uses the rr Re zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionCountCuspOfTrivialIdempotent.lean#L41-L46

import Definitions.hex_c7.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CovolumeIndependentOfFundamentalDomain
import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.rr_Re_zero (X : CData) (he : ∀ y, X.e y = 0) (hRe : X.I.IsRConvF X.μf X.fund X.R X.e X.Re) : X.Re = 0 := by sorry
