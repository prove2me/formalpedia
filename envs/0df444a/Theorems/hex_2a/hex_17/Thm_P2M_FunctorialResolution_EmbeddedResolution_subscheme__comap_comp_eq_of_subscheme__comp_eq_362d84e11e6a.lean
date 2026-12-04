-- Prove2me | Theorems.hex_2a.hex_17.Thm_P2M_FunctorialResolution_EmbeddedResolution_subscheme__comap_comp_eq_of_subscheme__comp_eq_362d84e11e6a
-- name    : P2M_FunctorialResolution_EmbeddedResolution_subscheme__comap_comp_eq_of_subscheme__comp_eq_362d84e11e6a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:26:34.044476+00:00
-- url     : https://prove2.me/theorems/2a17c943-2c8e-5220-871c-efc218cc4ff6
-- title:
--   P2 M Functorial Resolution Embedded Resolution subscheme  comap comp eq of subscheme  comp eq 362d84e11e6a: P2 M Functorial Resolution Embedded Resolution subscheme  comap comp eq of subscheme  comp e
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution subscheme  comap comp eq of subscheme  comp eq 362d84e11e6a construction uses the P2 M Functorial Resolution Embedded Resolution subscheme  comap comp eq of subscheme  comp eq 362d84e11e6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/BlowupLiftCongruence.lean#L83-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/BlowupLiftCongruence.lean#L83-L94

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_56.hex_92.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupOpenCover
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_21.hex_12.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupChartCongruence
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_01.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupLiftCongruence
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

theorem P2M_FunctorialResolution_EmbeddedResolution_subscheme__comap_comp_eq_of_subscheme__comp_eq_362d84e11e6a {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (hagree : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«subschemeι_comap_comp_eq_of_subschemeι_comp_eq» := P2M_FunctorialResolution_EmbeddedResolution_subscheme__comap_comp_eq_of_subscheme__comp_eq_362d84e11e6a
