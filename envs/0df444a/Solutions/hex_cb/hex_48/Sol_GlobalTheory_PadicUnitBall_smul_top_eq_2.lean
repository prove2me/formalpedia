-- Prove2me | solution 2 for GlobalTheory.PadicUnitBall.smul_top_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:59.749159+00:00
-- url     : https://prove2.me/submissions/951fe423-6657-4647-aabc-b717ca5d175b

import Mathlib
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicMemRangeCompleteDvrPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PadicUnitBall
variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {κ : FractionRing V →+* PadicAlgCl p}
theorem solution (I : Ideal V) : (I • ⊤ : Submodule V V) = I := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
