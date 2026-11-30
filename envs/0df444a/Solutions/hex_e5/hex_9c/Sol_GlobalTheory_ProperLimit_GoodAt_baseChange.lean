-- Prove2me | solution 1 for GlobalTheory.ProperLimit.GoodAt.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:30:17.766435+00:00
-- url     : https://prove2.me/submissions/388cb3c2-28ad-476c-b5c4-68e8d27b18d7

import Mathlib
import Definitions.hex_d2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFgIsSeparated
import Definitions.hex_20.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperOfPowerSeriesArcsOverAlgClosed
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversallyClosedOfIsClosedRange
import Theorems.hex_ef.hex_59.Thm_GlobalTheory_ProperLimit_universallyClosed_of_factor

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
namespace GoodAt
theorem _root_.solution {Y P Y' P' : Scheme.{0}} {q : Y ⟶ P} {q' : Y' ⟶ P'} {a : Y' ⟶ Y} {g : P' ⟶ P}
    (h : IsPullback a q' q g) {y : Y'} (H : GoodAt q (a y)) : GoodAt q' y := by
  obtain ⟨W, hW, _⟩ := H
  refine ⟨g ⁻¹ᵁ W, ?_, ?_⟩
  · change g (q' y) ∈ W
    rwa [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]
  · refine universallyClosed_of_factor (isPullback_morphismRestrict q W).flip (g ∣_ W)
      (v' := (q' ⁻¹ᵁ g ⁻¹ᵁ W).ι ≫ a) ?_
    rw [morphismRestrict_ι]
    exact (isPullback_morphismRestrict q' (g ⁻¹ᵁ W)).flip.paste_horiz h
end GoodAt
end GlobalTheory.ProperLimit
