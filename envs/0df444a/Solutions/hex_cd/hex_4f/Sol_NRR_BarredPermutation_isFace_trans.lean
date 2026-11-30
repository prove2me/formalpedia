-- Prove2me | solution 1 for NRR.BarredPermutation.isFace_trans
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:19:31.671019+00:00
-- url     : https://prove2.me/submissions/6817d216-5161-4028-8799-0a1a1fa70dbb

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
    {a b c : BarredPermutation p}
    (hab : a.IsFace b) (hbc : b.IsFace c) :
    a.IsFace c := by
  refine ⟨?_, ?_, hab.2.2.trans hbc.2.2⟩
  · intro i j hij
    exact hbc.1 i j (hab.1 i j hij)
  · intro i j hij
    have hbij : b.SameBlock i j := by
      apply Nat.le_antisymm
      · exact hab.1 i j (Nat.le_of_eq hij)
      · exact hab.1 j i (Nat.le_of_eq hij.symm)
    exact (hab.2.1 i j hij).trans (hbc.2.1 i j hbij)
end NRR.BarredPermutation
