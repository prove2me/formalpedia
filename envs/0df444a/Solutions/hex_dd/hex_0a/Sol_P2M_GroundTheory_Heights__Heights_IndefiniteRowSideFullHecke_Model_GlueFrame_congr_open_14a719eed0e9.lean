-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueFrame_congr_open_14a719eed0e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:12.679511+00:00
-- url     : https://prove2.me/submissions/f74b4564-0911-4494-8961-fb6b3e67e27f

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {X : Scheme.{0}} {ι : Type}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace GlueFrame
theorem _root_.solution (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X) {U U' : X.Opens}
    (hU : U = U') {G : Scheme.{0}} (t : G ⟶ U) (t' : G ⟶ U') (ht : t ≫ U.ι = t' ≫ U'.ι)
    (r : ∀ p, G ⟶ Xp p) (h : ∀ p, t ≫ U.ι = r p ≫ q p) (h' : ∀ p, t' ≫ U'.ι = r p ≫ q p) :
    GlueFrame U Xp q t r h ↔ GlueFrame U' Xp q t' r h' := by
  subst hU
  obtain rfl : t = t' := (cancel_mono U.ι).1 ht
  rfl
end GlueFrame
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
