-- Prove2me | solution 1 for LateralTheory.E.LeafDescendFPPf.diagramDescent_of_objects_pairs_triples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:17.960859+00:00
-- url     : https://prove2.me/submissions/06d54048-e5eb-4519-960e-66bab72d379c

import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_12.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendFPPf
import Theorems.hex_cf.hex_7a.Thm_LateralTheory_E_LeafDescendFPPf_fp_of_curve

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescendFPPf
namespace LateralTheory.E.LeafDescendFPPf
theorem _root_.solution (hO : LeafObjFP) (hP : LeafPairFP) (hT : LeafTripleFP) : LeafDescendFP := by
  intro k _ Ω _ _ C0 c0 hc0 C1 C2 γ1 γ2 h1 h2
  obtain ⟨R, hR, D0, q, v0, hq, hsq⟩ := hO k Ω c0 (fp_of_curve hc0)
  obtain ⟨R', hR', E0, E1, q', e1, w0, w1, hq', he1, hs0, hs1, hc⟩ :=
    hP k Ω R hR c0 γ1 (fp_of_curve h1) q v0 hq hsq
  exact hT k Ω R' hR' c0 γ1 γ2 (fp_of_curve h2) q' e1 w0 w1 hq' he1 hs0 hs1 hc
end LateralTheory.E.LeafDescendFPPf
