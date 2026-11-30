-- Prove2me | Theorems.hex_2c.hex_da.Thm_Formalism_MainNotions_SelectionLemmas_Pf_good_path_weight
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:43:52.944639+00:00
-- url     : https://prove2.me/theorems/2cda4eb8-23b2-57de-9448-6136e7246b98
-- title:
--   Pf: good path weight
-- statement:
--   The Pf construction uses the good path weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightAlt.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightAlt.lean#L10-L11

import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_f4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.good_path_weight (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : GoodPathWeight 1088 := by sorry
