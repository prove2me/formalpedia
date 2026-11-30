-- Prove2me | Theorems.hex_18.hex_4c.Thm_FunctorialResolution_EmbeddedResolution_LocalResolutionData_isProper_lastStructMap
-- name    : FunctorialResolution.EmbeddedResolution.LocalResolutionData.isProper_lastStructMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T11:53:01.030121+00:00
-- url     : https://prove2.me/theorems/184c43b0-3108-48c0-94f4-97f90ea6d6f0
-- title:
--   Local Resolution Data: is Proper last Struct Map
-- statement:
--   The Local Resolution Data construction uses the is Proper last Struct Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/LocalResolutionProper.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/StrongResolution/LocalResolutionProper.lean#L29-L41

import Mathlib
import Definitions.hex_b8.hex_c5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_19.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_LocalResolutionProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.LocalResolutionData
variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SequenceOfBlowups X}

theorem FunctorialResolution.EmbeddedResolution.LocalResolutionData.isProper_lastStructMap (d : LocalResolutionData k f s) : IsProper s.lastStructMap := by sorry
