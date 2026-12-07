-- Prove2me | solution 2 for GlobalTheory.bwdDiff_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:12.126047+00:00
-- url     : https://prove2.me/submissions/74830be8-c6b5-4871-a94b-cb679ef61753

import Mathlib
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Finset
variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]
theorem solution (g : G) (φ : G → M) (x : G) : bwdDiff g φ x = φ x - φ (x - g) := by 
  rfl
