-- Prove2me | solution 1 for GlobalTheory.ProperLimit.isLocallyClosed_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:33:08.080286+00:00
-- url     : https://prove2.me/submissions/e519e984-e3ff-4f1d-b17a-509957835c91

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_20.hex_76.Thm_GlobalTheory_ProperLimit_range_eq_of_isPullback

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
theorem _root_.solution {Y P : Scheme.{0}} {q : Y ⟶ P} (H : ∀ y, GoodAt q y) :
    IsLocallyClosed (Set.range q) := by
  refine ((isLocallyClosed_tfae (Set.range q)).out 0 2).2 ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨W, hW, _⟩ := H y
  refine ⟨W, W.2.mem_nhds hW, ?_⟩
  have := (q ∣_ W).isClosedMap.isClosed_range
  rw [range_eq_of_isPullback (isPullback_morphismRestrict q W).flip] at this
  exact this
end GlobalTheory.ProperLimit
