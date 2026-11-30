-- Prove2me | solution 1 for LateralTheory.E.LeafSpreadSmoothAffSmPf.leafAvoidConstructible_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:12:20.760538+00:00
-- url     : https://prove2.me/submissions/ae35ff81-d8a3-49be-8708-ab2229332e76

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Theorems.hex_04.hex_8b.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafInvert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothAffSmPf
namespace LateralTheory.E.LeafSpreadSmoothAffSmPf
theorem _root_.solution (hN : LeafGenericNbhd) : LeafAvoidConstructible := by
  intro k _ Ω _ _ R hR T hT hgen
  obtain ⟨f, hf, hfT⟩ := hN k Ω R hR T hT hgen
  obtain ⟨S, h, hS, hw⟩ := leafInvert k Ω R hR f hf
  exact ⟨S, h, hS, fun w hwT => hw w (hfT _ hwT)⟩
end LateralTheory.E.LeafSpreadSmoothAffSmPf
