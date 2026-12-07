-- Prove2me | solution 2 for Reformulated.TransposeInverseTheory.map_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:28:22.734483+00:00
-- url     : https://prove2.me/submissions/8ee70026-fda3-4191-892b-8daa0ecc5e82

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AutomorphicArithmetic_IntegralCasts_TransposeInverse_TransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Reformulated Reformulated.TransposeInverseTheory
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
theorem solution {S : Type*} [CommRing S] (f : R →+* S) (g : GL n R) :
    GeneralLinearGroup.map f (transposeInv g) = transposeInv (GeneralLinearGroup.map f g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
