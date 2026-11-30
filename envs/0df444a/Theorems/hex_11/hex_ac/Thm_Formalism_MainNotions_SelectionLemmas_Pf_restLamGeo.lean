-- Prove2me | Theorems.hex_11.hex_ac.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restLamGeo
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restLamGeo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:03.613394+00:00
-- url     : https://prove2.me/theorems/11acf434-f2e5-5df6-a827-3dc53c2d8ea6
-- title:
--   Pf: rest Lam Geo
-- statement:
--   The Pf construction uses the rest Lam Geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamMZero.lean#L213-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/LamMZero.lean#L213-L324

import Definitions.hex_2a.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamImgApply
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_43.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_CoarseLabelFactorisation
import Definitions.hex_49.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_LamMZero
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.restLamGeo (C₀ : ℝ) : RestLamGeo C₀ := by sorry
