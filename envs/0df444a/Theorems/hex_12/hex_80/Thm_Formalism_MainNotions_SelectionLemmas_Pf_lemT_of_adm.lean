-- Prove2me | Theorems.hex_12.hex_80.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lemT_of_adm
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.lemT_of_adm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:47:32.566146+00:00
-- url     : https://prove2.me/theorems/1280963c-6af2-54a5-9624-36e256926be5
-- title:
--   Pf: lem T of adm
-- statement:
--   The Pf construction uses the lem T of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfTopCount.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/GoodPathWeightOfTopCount.lean#L11-L12

import Definitions.hex_64.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DistAddTwoLeOfSameVec
import Definitions.hex_48.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ProdFromSelfEqOne
import Definitions.hex_77.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypOfTypical
import Definitions.hex_67.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightOfTopCount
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf.T

theorem Formalism.MainNotions.SelectionLemmas.Pf.lemT_of_adm (D : Formalism.BasicNotions.D7) (hAdm : AdmB D) : LemT := by sorry
