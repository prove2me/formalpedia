-- Prove2me | solution 2 for ReciprocityTheory.Coh.cx_smul_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:08.058487+00:00
-- url     : https://prove2.me/submissions/b9fa8faa-da60-461c-b7e1-bd7a137872c0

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
