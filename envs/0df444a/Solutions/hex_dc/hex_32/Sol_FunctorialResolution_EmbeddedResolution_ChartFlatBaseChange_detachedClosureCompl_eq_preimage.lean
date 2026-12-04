-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.ChartFlatBaseChange.detachedClosureCompl_eq_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:46.568642+00:00
-- url     : https://prove2.me/submissions/2ae4a8ad-2128-4c9f-993f-427f93db5efc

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
import Theorems.hex_cb.hex_78.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_detachedClosureCompl_coe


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
namespace FunctorialResolution.EmbeddedResolution.ChartFlatBaseChange
theorem _root_.solution (F : ChartFlatBaseChange S S') (j : ℕ) (hj : j < S'.length) :
    S'.detachedClosureCompl j = (F.strictTransformComparison j hj.le) ⁻¹ᵁ (S.detachedClosureCompl (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.detachedClosureCompl j) : Set ↥(S'.strictTransform j))
      = (↑(S'.detachedClosure j) : Set ↥(S'.strictTransform j))ᶜ := S'.detachedClosureCompl_coe j
  have h2 : (↑((F.strictTransformComparison j hj.le) ⁻¹ᵁ (S.detachedClosureCompl (F.reindex j)))
        : Set ↥(S'.strictTransform j))
      = (fun x : ↥(S'.strictTransform j) => (F.strictTransformComparison j hj.le) x) ⁻¹'
        (↑(S.detachedClosureCompl (F.reindex j)) : Set ↥(S.strictTransform (F.reindex j))) := rfl
  rw [h1, h2, S.detachedClosureCompl_coe (F.reindex j), Set.preimage_compl,
    F.coe_detachedClosure_eq_preimage j hj]
end FunctorialResolution.EmbeddedResolution.ChartFlatBaseChange
