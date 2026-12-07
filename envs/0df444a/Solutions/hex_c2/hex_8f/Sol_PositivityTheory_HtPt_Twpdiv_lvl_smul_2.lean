-- Prove2me | solution 2 for PositivityTheory.HtPt.Twpdiv.lvl_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:38:29.131081+00:00
-- url     : https://prove2.me/submissions/52e2a5ef-4775-46d4-a6a7-5bf1ce552b69

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_58.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G : PDivGroup p O}
theorem solution (n : ℕ) (a : ℤ_[p]) (x : G.Tate) : lvl G n (a • x) = digit n a • lvl G n x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
