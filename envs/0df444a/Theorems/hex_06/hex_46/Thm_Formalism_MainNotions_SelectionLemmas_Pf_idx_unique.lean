-- Prove2me | Theorems.hex_06.hex_46.Thm_Formalism_MainNotions_SelectionLemmas_Pf_idx_unique
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.idx_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:54.123834+00:00
-- url     : https://prove2.me/theorems/0646b69d-eef7-4068-b0bf-2a54be4aa697
-- title:
--   Pf: idx unique
-- statement:
--   The Pf construction uses the idx unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopDegreeComparison.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/TopDegreeComparison.lean#L12-L21

import Definitions.hex_3f.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantMultihomogeneous
import Definitions.hex_66.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopOccursInAtMostTwoSegments
import Definitions.hex_b0.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TopDegreeComparison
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

theorem Formalism.MainNotions.SelectionLemmas.Pf.idx_unique {e : ℤ → ℤ} (hm : StrictMono e) {a b x : ℤ} (h1 : e (a - 1) < x) (h2 : x ≤ e a)
    (h3 : e (b - 1) < x) (h4 : x ≤ e b) : a = b := by sorry
