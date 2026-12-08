-- Prove2me | solution 3 for GroundTheory.Automorphic.krylov_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:34.298918+00:00
-- url     : https://prove2.me/submissions/382bc5f0-7e47-4ae0-8ec4-e52df42437a5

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
