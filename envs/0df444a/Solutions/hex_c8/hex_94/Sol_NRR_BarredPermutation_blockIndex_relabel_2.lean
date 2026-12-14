-- Prove2me | solution 2 for NRR.BarredPermutation.blockIndex_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:23:00.433715+00:00
-- url     : https://prove2.me/submissions/8d9a83b8-bc25-41cd-bdbf-e4b4a3aeb14a

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
theorem solution
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) (i : Fin p) :
    (c.relabel σ).blockIndex i = c.blockIndex (σ.symm i) := by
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
  | (try unfold c.relabel; try unfold blockIndex; try unfold c.blockIndex; first | rfl | omega | ring | norm_num | simp_all | grind)
