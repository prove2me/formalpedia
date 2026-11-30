-- Prove2me | solution 1 for GlobalTheory.Specialise.Specializes.of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:10.874789+00:00
-- url     : https://prove2.me/submissions/b206f23c-c9bd-445f-976a-6facc97cdfa8

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}}
variable {hi : Function.Injective i} {ev : R →+* C} {p : X ⟶ S} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {y : Sp C ⟶ X}
namespace GlobalTheory.Specialise
namespace Specializes
theorem _root_.solution (hi : Function.Injective i) (ev : R →+* C) {z : Sp R ⟶ X} (hz : z ≫ p = b) :
    Specializes hi ev p b (spMap i ≫ z) (spMap ev ≫ z) :=
  ⟨spMap (algebraMap R _) ≫ z, by rw [Category.assoc, hz], spMap_spMap (LocAt.emb_algebraMap hi ev) z,
    spMap_spMap (LocAt.eval_algebraMap ev) z⟩
end Specializes
end GlobalTheory.Specialise
