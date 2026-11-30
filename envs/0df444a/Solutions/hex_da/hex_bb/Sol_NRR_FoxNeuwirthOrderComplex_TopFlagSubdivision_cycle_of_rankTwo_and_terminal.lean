-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.cycle_of_rankTwo_and_terminal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:50:08.374241+00:00
-- url     : https://prove2.me/submissions/8935ae94-6f23-49b2-a196-c0b3f2b741c0

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Theorems.hex_64.hex_d0.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_boundary_eq_zero_of_internal_terminal

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution
    (hrank : RankTwoCancellationTheorem)
    (hterminal : TerminalMultiplicityTheorem) :
    ∀ {p : Nat} (hp : Nat.Prime p), boundary hp = 0 := by
  intro p hp
  exact boundary_eq_zero_of_internal_terminal hp (hrank hp) (hterminal hp)
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
