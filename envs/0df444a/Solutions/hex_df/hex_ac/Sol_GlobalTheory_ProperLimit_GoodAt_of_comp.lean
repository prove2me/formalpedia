-- Prove2me | solution 1 for GlobalTheory.ProperLimit.GoodAt.of_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:29.165068+00:00
-- url     : https://prove2.me/submissions/cd8f0de3-d228-4dcd-b913-c4ab5b768bc3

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
namespace GoodAt
theorem _root_.solution {Y P Y' P' : Scheme.{0}} {q : Y ⟶ P} {q' : Y' ⟶ P'} {a : Y' ⟶ Y} {g : P' ⟶ P}
    [UniversallyClosed a] [IsSeparated g] (h : a ≫ q = q' ≫ g) {y : Y'} (H : GoodAt q (a y)) : GoodAt q' y := by
  obtain ⟨W, hW, _⟩ := H
  refine ⟨g ⁻¹ᵁ W, ?_, ?_⟩
  · change g (q' y) ∈ W
    rwa [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
  · have h₁ : UniversallyClosed ((a ≫ q) ∣_ W) := by
      rw [morphismRestrict_comp]
      infer_instance
    rw [h, morphismRestrict_comp] at h₁
    exact UniversallyClosed.of_comp_of_isSeparated _ (g ∣_ W)
end GoodAt
end GlobalTheory.ProperLimit
