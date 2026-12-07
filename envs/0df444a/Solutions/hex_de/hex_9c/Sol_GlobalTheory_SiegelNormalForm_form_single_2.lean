-- Prove2me | solution 2 for GlobalTheory.SiegelNormalForm.form_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:19:58.387481+00:00
-- url     : https://prove2.me/submissions/bafa9ed8-70ed-41fd-a0ca-4fff92678c66

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix Filter Topology
open scoped BigOperators Real
open GlobalTheory GlobalTheory.SiegelNormalForm
variable {g : ℕ}
open Complex Matrix Filter Topology
open scoped BigOperators Real
variable {g : ℕ}
theorem solution (Y : Matrix (Fin g) (Fin g) ℂ)
    (i j : Fin g) :
    (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ Y *ᵥ star (Pi.single j 1 : Fin g → ℂ) = Y i j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
