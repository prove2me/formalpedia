-- Prove2me | Theorems.hex_08.hex_a6.Thm_P2M_FunctorialResolution_EmbeddedResolution_ChartFlatBaseChange_detachedSchemeComparison_comp_detached__26caee472b73
-- name    : P2M_FunctorialResolution_EmbeddedResolution_ChartFlatBaseChange_detachedSchemeComparison_comp_detached__26caee472b73
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:17.65348+00:00
-- url     : https://prove2.me/theorems/08a6b203-048e-58bf-a31c-4140877e045e
-- title:
--   P2 M Functorial Resolution Embedded Resolution Chart Flat Base Change detached Scheme Comparison comp detached  26caee472b73: P2 M Functorial Resolution Embedded Resolution Chart Flat Base Change deta
-- statement:
--   The P2 M Functorial Resolution Embedded Resolution Chart Flat Base Change detached Scheme Comparison comp detached  26caee472b73 construction uses the P2 M Functorial Resolution Embedded Resolution Chart Flat Base Change detached Scheme Comparison comp detached  26caee472b73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/DetachedLocusFlatBaseChange.lean#L183-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/DetachedLocusFlatBaseChange.lean#L183-L187

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_b6.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartFlatBaseChange
import Definitions.hex_0a.hex_f1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_VanishingIdealOfComponents
import Definitions.hex_c2.hex_2e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IrreducibleComponentsFlatPreimage
import Definitions.hex_15.hex_8c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_SupportFlatPullback
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_7d.hex_b4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DiscardedLocus
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_a4.hex_a5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_DetachedLocusFlatBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {pY' : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType pY']
open FunctorialResolution.EmbeddedResolution.ChartFlatBaseChange
variable {S : EmbeddedBlowupSequence k Y pY} {S' : EmbeddedBlowupSequence k' Y' pY'}

theorem P2M_FunctorialResolution_EmbeddedResolution_ChartFlatBaseChange_detachedSchemeComparison_comp_detached__26caee472b73 (F : ChartFlatBaseChange S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.length) :
    F.detachedSchemeComparison j hj ≫ S.detachedι (F.reindex j) =
      S'.detachedι j ≫ F.strictTransformComparison j hj.le := by sorry

alias «FunctorialResolution».«EmbeddedResolution».«ChartFlatBaseChange».«detachedSchemeComparison_comp_detachedι» := P2M_FunctorialResolution_EmbeddedResolution_ChartFlatBaseChange_detachedSchemeComparison_comp_detached__26caee472b73
