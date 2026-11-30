-- Prove2me | solution 1 for GlobalTheory.ProperLimit.universallyClosed_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:23:41.661262+00:00
-- url     : https://prove2.me/submissions/45d29583-a8ce-441c-b55c-89478fea3ee4

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange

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
theorem _root_.solution {Y P V U V' U' : Scheme.{0}} {q : Y ⟶ P} {v : V ⟶ Y} {r : V ⟶ U}
    {j : U ⟶ P} (h : IsPullback v r q j) [UniversallyClosed r] {v' : V' ⟶ Y} {r' : V' ⟶ U'} (m : U' ⟶ U)
    (h' : IsPullback v' r' q (m ≫ j)) : UniversallyClosed r' := by
  have H : IsPullback (h.lift v' (r' ≫ m) (by rw [Category.assoc, h'.w])) r' r m :=
    IsPullback.of_right (by rwa [h.lift_fst]) (h.lift_snd _ _ _) h
  exact MorphismProperty.of_isPullback H ‹_›
end GlobalTheory.ProperLimit
