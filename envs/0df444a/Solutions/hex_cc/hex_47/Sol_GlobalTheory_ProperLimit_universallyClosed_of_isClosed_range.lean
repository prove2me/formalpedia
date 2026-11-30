-- Prove2me | solution 1 for GlobalTheory.ProperLimit.universallyClosed_of_isClosed_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:31:42.094359+00:00
-- url     : https://prove2.me/submissions/8f24a53d-3c9a-4373-96ca-9c3a63f24c8c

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
theorem _root_.solution {Y P : Scheme.{0}} {q : Y ⟶ P} (H : ∀ y, GoodAt q y)
    (h : IsClosed (Set.range q)) : UniversallyClosed q := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @UniversallyClosed) fun z => ?_
  by_cases hz : z ∈ Set.range q
  · obtain ⟨y, rfl⟩ := hz
    exact H y
  · let W : P.Opens := ⟨(Set.range q)ᶜ, h.isOpen_compl⟩
    refine ⟨W, hz, ?_⟩
    have : IsEmpty (q ⁻¹ᵁ W : Y.Opens) := ⟨fun y => y.2 ⟨y.1, rfl⟩⟩
    infer_instance
end GlobalTheory.ProperLimit
