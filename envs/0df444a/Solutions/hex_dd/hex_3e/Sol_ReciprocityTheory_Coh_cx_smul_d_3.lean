-- Prove2me | solution 3 for ReciprocityTheory.Coh.cx_smul_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:07.491225+00:00
-- url     : https://prove2.me/submissions/46a910f9-d722-4157-9852-f89e8c0d9afe

import Definitions.hex_72.hex_ec.Def_ReciprocityTheory_GroupCohomology_TransgressionStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_0a.hex_b5.Def_ReciprocityTheory_GroupCohomology_LocaliseA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open Cx Function
universe u
variable {R : Type u} [CommRing R] {A B : Cx R}
theorem solution {n : ℕ} (t : R) (x : B.X n) : B.d n (t • x) = t • B.d n x := by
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
  | (try unfold B.d; first | rfl | omega | ring | norm_num | simp_all | grind)
