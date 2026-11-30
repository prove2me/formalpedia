-- Prove2me | solution 1 for LateralTheory.E.LeafGlueProperPf.LeafGlueProper_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:07.626253+00:00
-- url     : https://prove2.me/submissions/f9de9687-4a70-4dd9-9964-53d9ba872152

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution (h1 : LeafGlueExists) (h2 : LeafGlueIntegral) (h3 : LeafGlueNormal) (h4 : LeafGlueDim)
    (h5 : LeafGlueIsProper) (h6 : LeafGlueGeneric) : LateralTheory.E.LeafNormalModelPf.LeafGlueProper := by
  intro Ω L _ _ _ A B u hu huA huB hfA hfB hicA hicB hdA hdB hfrA hfrB hadj hV
  have h : GH Ω L A B u := ⟨hu, huA, huB, hfA, hfB, hicA, hicB, hdA, hdB, hfrA, hfrB, hadj, hV⟩
  obtain ⟨G⟩ := h1 Ω L A B u h
  obtain ⟨x, ψ, hx, hψ⟩ := h6 Ω L A B u h G
  exact ⟨G.C0, G.c0, x, ψ, h2 Ω L A B u h G, h5 Ω L A B u h G, h3 Ω L A B u h G, h4 Ω L A B u h G, hx, hψ⟩
end LateralTheory.E.LeafGlueProperPf
