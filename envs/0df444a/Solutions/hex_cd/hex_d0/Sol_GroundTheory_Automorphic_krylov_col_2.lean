-- Prove2me | solution 2 for GroundTheory.Automorphic.krylov_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:59:38.708484+00:00
-- url     : https://prove2.me/submissions/7ff960d9-990a-4049-8815-963e21b6df6f

import Mathlib
import Definitions.hex_01.hex_86.Def_GroundTheory_AutomorphicForms_StableConjCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Polynomial Module Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
theorem solution (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (k : Fin n) :
    (krylov M v).col k = M ^ (k : ℕ) *ᵥ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
