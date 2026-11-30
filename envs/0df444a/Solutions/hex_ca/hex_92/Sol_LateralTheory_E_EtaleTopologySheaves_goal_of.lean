-- Prove2me | solution 1 for LateralTheory.E.EtaleTopologySheaves.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:00:58.444155+00:00
-- url     : https://prove2.me/submissions/484ab63a-131f-4616-a38c-829adffa66e9

import Mathlib
import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
import Definitions.hex_da.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepCut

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
open LateralTheory LateralTheory.E LateralTheory.E.EtaleTopologySheaves
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut
variable (q : ℕ) (i : ℤ)
namespace LateralTheory.E.EtaleTopologySheaves
theorem _root_.solution (hC : LeafCons) (hD : LeafDeg) : LateralTheory.E.LeafGhostRelCut.LeafRep := by
  intro hy q _ k _ hq i B W Y0 Y1 Y2 b ι _ V hV p g1 g2 h0 h1 h2 hA
  obtain ⟨K0, K1, K2, L, f, g, ℓ, l0, l1, l2, lL, e0, e2, eL, r0, r1, r2, rL, mf, mg, mℓ, hinj, hsurj, c0, cL⟩ :=
    hC q i ι p g1 g2
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ :=
    hD hy q k hq i b ι V hV p g1 g2 h0 h1 h2 hA K0 K1 K2 L f g ℓ l0 l1 l2 lL r0 r1 r2 rL mf mg mℓ
  exact ⟨SShv B q, inferInstance, inferInstance, inferInstance, (OU B q).obj (top B), K0, K1, K2, L, f, g, ℓ, e0, e2, eL,
    d1, d2, d3, d4, d5, d6, hinj, hsurj, c0, cL⟩
end LateralTheory.E.EtaleTopologySheaves
