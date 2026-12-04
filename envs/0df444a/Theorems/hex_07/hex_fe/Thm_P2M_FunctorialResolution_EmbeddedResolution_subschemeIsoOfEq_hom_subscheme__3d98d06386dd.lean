-- Prove2me | Theorems.hex_07.hex_fe.Thm_P2M_FunctorialResolution_EmbeddedResolution_subschemeIsoOfEq_hom_subscheme__3d98d06386dd
-- name    : P2M_FunctorialResolution_EmbeddedResolution_subschemeIsoOfEq_hom_subscheme__3d98d06386dd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:53:35.528256+00:00
-- url     : https://prove2.me/theorems/07feaddf-f464-5890-afff-717a90700f25
-- title:
--   P2 M Functorial Resolution Embedded Resolution subscheme Iso Of Eq hom subscheme  3d98d06386dd: P2 M Functorial Resolution Embedded Resolution subscheme Iso Of Eq hom subscheme  3d98d06386dd
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution subscheme Iso Of Eq hom subscheme  3d98d06386dd construction uses the P2 M Functorial Resolution Embedded Resolution subscheme Iso Of Eq hom subscheme  3d98d06386dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/ChartPushforward.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/ChartPushforward.lean#L23-L26

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_21.hex_80.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_StrictTransformClosedImmersion
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_7e.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrictTransformTower
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_e6.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem P2M_FunctorialResolution_EmbeddedResolution_subschemeIsoOfEq_hom_subscheme__3d98d06386dd {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (subschemeIsoOfEq h).hom ≫ J.subschemeι = I.subschemeι := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«subschemeIsoOfEq_hom_subschemeι» := P2M_FunctorialResolution_EmbeddedResolution_subschemeIsoOfEq_hom_subscheme__3d98d06386dd
