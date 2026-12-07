-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.e_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:09.323472+00:00
-- url     : https://prove2.me/submissions/eb1e1691-9433-47d7-af3d-0be89e0264c8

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
theorem solution (a b : ℕ) : rho a b ≫ lineNat a = sig a b ≫ lineNat (a + b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
