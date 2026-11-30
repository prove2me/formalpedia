-- Prove2me | solution 1 for NRR.BarredPermutation.blockIndex_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:09:23.794766+00:00
-- url     : https://prove2.me/submissions/bb470afd-c579-49d7-89bf-7bee1046a8f4

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) (i : Fin p) :
    (c.relabel σ).blockIndex i = c.blockIndex (σ.symm i) := by
  rfl
end NRR.BarredPermutation
