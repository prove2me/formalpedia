-- Prove2me | solution 3 for PositivityTheory.HtPt.Twpdiv.lvl_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:54:19.920846+00:00
-- url     : https://prove2.me/submissions/11bd1b3b-8c28-41d1-bc9b-3b98f837658d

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
  | (try unfold lvl; try unfold digit; first | rfl | omega | ring | norm_num | simp_all | grind)
