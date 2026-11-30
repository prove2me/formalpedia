-- Prove2me | solution 1 for GlobalTheory.ProperLimit.universallyClosed_snd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:01.902072+00:00
-- url     : https://prove2.me/submissions/e4dddcaa-11fa-46b3-afff-52ecbc95e777

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_e5.hex_9c.Thm_GlobalTheory_ProperLimit_GoodAt_baseChange
import Theorems.hex_20.hex_76.Thm_GlobalTheory_ProperLimit_range_eq_of_isPullback
import Theorems.hex_cc.hex_47.Thm_GlobalTheory_ProperLimit_universallyClosed_of_isClosed_range
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.ProperLimit
namespace GlobalTheory.ProperLimit
theorem _root_.solution {X Y P S T : Scheme.{0}} {p : X ⟶ S} {π : Y ⟶ X} {q : Y ⟶ P} {t : P ⟶ S}
    [UniversallyClosed π] [Surjective π] [IsProper t] (w : π ≫ p = q ≫ t) (H : ∀ y, GoodAt q y) (g : T ⟶ S) :
    UniversallyClosed (pullback.snd p g) ↔ IsClosed (pullback.fst t g ⁻¹' Set.range q) := by
  have hq := IsPullback.of_hasPullback q (pullback.fst t g)
  let π' : pullback q (pullback.fst t g) ⟶ pullback p g :=
    pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, w, hq.w_assoc, pullback.condition, Category.assoc])
  have e : π' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  have hπ : IsPullback (pullback.fst _ _) π' π (pullback.fst p g) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (.of_hasPullback p g)
    rw [e, w]
    exact hq.paste_vert (.of_hasPullback t g)
  have : UniversallyClosed π' := MorphismProperty.of_isPullback hπ ‹_›
  have : Surjective π' := MorphismProperty.of_isPullback hπ ‹_›
  rw [← range_eq_of_isPullback hq]
  constructor
  · intro _
    have : UniversallyClosed (pullback.snd q (pullback.fst t g) ≫ pullback.snd t g) := by
      rw [← e]
      infer_instance
    have := UniversallyClosed.of_comp_of_isSeparated (pullback.snd q (pullback.fst t g)) (pullback.snd t g)
    exact (pullback.snd q (pullback.fst t g)).isClosedMap.isClosed_range
  · intro h
    have := universallyClosed_of_isClosed_range (fun y => (H _).baseChange hq (y := y)) h
    have : UniversallyClosed (π' ≫ pullback.snd p g) := by
      rw [e]
      infer_instance
    exact UniversallyClosed.of_comp_surjective π' _
end GlobalTheory.ProperLimit
