-- Prove2me | solution 1 for NRR.BarredPermutation.isFace_refl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:13:27.566989+00:00
-- url     : https://prove2.me/submissions/a9aea8e4-6eca-4ad3-9fde-2dbfce926fb3

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation
namespace NRR.BarredPermutation
theorem _root_.solution (a : BarredPermutation p) :
    a.IsFace a := by
  refine ⟨?_, ?_, le_rfl⟩
  · intro i j hij
    exact hij
  · intro i j hij
    exact Iff.rfl
end NRR.BarredPermutation
