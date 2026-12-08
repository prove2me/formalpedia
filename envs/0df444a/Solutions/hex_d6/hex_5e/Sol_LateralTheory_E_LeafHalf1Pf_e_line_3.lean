-- Prove2me | solution 3 for LateralTheory.E.LeafHalf1Pf.e_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:26.096336+00:00
-- url     : https://prove2.me/submissions/40a22ab0-0973-434d-a379-89e1a56eb50b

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rho; try unfold lineNat; try unfold sig; first | rfl | omega | ring | norm_num | simp_all | grind)
