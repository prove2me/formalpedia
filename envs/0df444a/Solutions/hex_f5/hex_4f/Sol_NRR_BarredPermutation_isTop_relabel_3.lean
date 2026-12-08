-- Prove2me | solution 3 for NRR.BarredPermutation.isTop_relabel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:05:13.894004+00:00
-- url     : https://prove2.me/submissions/ac872606-b293-4b1a-960b-685b48ce229e

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
theorem solution
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).IsTop ↔ c.IsTop := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold c.relabel; try unfold IsTop; try unfold c.IsTop; first | tauto | simp_all | grind | aesop)
