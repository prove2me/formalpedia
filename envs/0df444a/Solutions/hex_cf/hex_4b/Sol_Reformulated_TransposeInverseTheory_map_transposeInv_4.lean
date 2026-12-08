-- Prove2me | solution 4 for Reformulated.TransposeInverseTheory.map_transposeInv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:05.384093+00:00
-- url     : https://prove2.me/submissions/d1a92690-0e26-44b9-af71-b585a4321ae2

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold GeneralLinearGroup.map; try unfold transposeInv; first | rfl | ring | abel | norm_num | simp_all | grind)
