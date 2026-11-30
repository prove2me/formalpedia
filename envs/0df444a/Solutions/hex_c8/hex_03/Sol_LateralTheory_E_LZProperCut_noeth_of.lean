-- Prove2me | solution 1 for LateralTheory.E.LZProperCut.noeth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:20.670828+00:00
-- url     : https://prove2.me/submissions/2f90d571-2378-465f-844a-5331b2321c1f

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.LineZeroCut
open LateralTheory LateralTheory.E LateralTheory.E.LZProperCut
namespace LateralTheory.E.LZProperCut
theorem _root_.solution (hS : LZStein) (hH : LZHensFinite) (hP : LZPreimage) (hF : LZFibre)
    (A : Type) [CommRing A] [IsLocalRing A] [HenselianLocalRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    (r : X ⟶ Spec (CommRingCat.of A)) (hr : IsProper r) (hX : ConnectedSpace X) :
    PreconnectedSpace ↑(pullback r (cpt A)) := by
  apply hF A r
  obtain ⟨B, _, _, _, s, hs, hconn, hfib⟩ := hS A r hr
  have hB := hconn hX
  have : IsLocalRing B := hH A B hB
  have key : r.base ⁻¹' {IsLocalRing.closedPoint A} = s.base ⁻¹' {IsLocalRing.closedPoint B} := by
    rw [← hP A B, ← hs]
    rfl
  rw [key]
  exact hfib _
end LateralTheory.E.LZProperCut
