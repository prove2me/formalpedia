-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.e_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:13.871969+00:00
-- url     : https://prove2.me/submissions/b4442c5b-3924-49e5-a186-80c24dce36ac

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution (a b : ℕ) : rho a b ≫ lineNat a = sig a b ≫ lineNat (a + b) := by
  ext A
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun v w p => HEq.rfl)
end LateralTheory.E.LeafHalf1Pf
