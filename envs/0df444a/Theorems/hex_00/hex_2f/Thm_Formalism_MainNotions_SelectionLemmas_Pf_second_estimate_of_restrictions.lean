-- Prove2me | Theorems.hex_00.hex_2f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_second_estimate_of_restrictions
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.second_estimate_of_restrictions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:33.954157+00:00
-- url     : https://prove2.me/theorems/002f3788-0c51-45d7-b502-54841c3b7479
-- title:
--   Pf: second estimate of restrictions
-- statement:
--   The Pf construction uses the second estimate of restrictions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree.lean#L21-L27

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_56.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestCountOf
import Definitions.hex_e5.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeight
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Definitions.hex_91.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SelIsComplRestrictSupport
import Definitions.hex_2e.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FiniteRestrictSupport
import Definitions.hex_24.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNonzeroModUniformiser
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Definitions.hex_9a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumSingleApplyZero
import Definitions.hex_43.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BetaRatioBound
import Definitions.hex_f4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_GoodPathWeightAlt
import Definitions.hex_37.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_RestLamOf
import Definitions.hex_15.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_M0LeBwOfIsW
import Definitions.hex_9f.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_BfamAtWLetterEq
import Definitions.hex_f7.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.second_estimate_of_restrictions (D : Formalism.BasicNotions.D7) (h41 : DiscriminantNonzeroModUniformiser) (h45 : AdmB D → GeneratorModuloUniformiser 1088)
    (hLam : AdmB D → RestLam 1088) (hPad : RestPad 1088) (hSum : RestSum 1088 1)
    (hMem : AdmB D → RestMem 1088) (hInd : AdmB D → RestInd 1088)
    (hT1 : AdmB D → GoodPathWeight 1088) (hMon : RestMon 1088) : SecondPartClosed D := by sorry
