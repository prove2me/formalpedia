-- Prove2me | Theorems.hex_18.hex_a0.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restInd_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restInd_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:03.17401+00:00
-- url     : https://prove2.me/theorems/18a0739a-89ff-5603-898d-af053917ca80
-- title:
--   Pf: rest Ind of
-- statement:
--   The Pf construction uses the rest Ind of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L162-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/ScaleSCoeffZero.lean#L162-L188

import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_5a.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ScaleSCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.restInd_of (C₀ : ℝ) (hK : RestKey C₀) : RestInd C₀ := by sorry
