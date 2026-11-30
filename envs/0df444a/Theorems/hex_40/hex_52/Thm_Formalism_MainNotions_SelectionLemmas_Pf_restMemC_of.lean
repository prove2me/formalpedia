-- Prove2me | Theorems.hex_40.hex_52.Thm_Formalism_MainNotions_SelectionLemmas_Pf_restMemC_of
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.restMemC_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:45:29.589135+00:00
-- url     : https://prove2.me/theorems/4052ebe3-6c03-57cf-9be4-848fc730a609
-- title:
--   Pf: rest Mem C of
-- statement:
--   The Pf construction uses the rest Mem C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L69-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/M0LeBwOfIsW.lean#L69-L158

import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.restMemC_of (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : RestMemC 1088 := by sorry
