-- Prove2me | solution 1 for LateralTheory.E.LeafOfRingsLocSurjPf.LeafOfRingsLocSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:03:34.78111+00:00
-- url     : https://prove2.me/submissions/e7763ba5-394a-4b4d-8899-36b2d596520c

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
import Theorems.hex_eb.hex_9d.Thm_LateralTheory_E_LeafOfRingsLocSurjPf_cover_hit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafOfRingsLocSurjPf
namespace LateralTheory.E.LeafOfRingsLocSurjPf
theorem _root_.solution : LateralTheory.E.E8.TwSec.LeafOfRingsLocSurj := by
  intro R _ M X s x
  have hS := Presheaf.imageSieve_mem Scheme.etaleTopology
    (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ M)) (U := op X) s
  obtain ⟨U, w, hw, hx, t, ht⟩ := cover_hit _ hS x
  exact ⟨U, w, hw, hx, t, ht.symm⟩
end LateralTheory.E.LeafOfRingsLocSurjPf
