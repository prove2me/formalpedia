-- Prove2me | Theorems.hex_26.hex_73.Thm_MixedTomoReduction_proposition_2_3
-- name    : MixedTomoReduction.proposition_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:36.198654+00:00
-- url     : https://prove2.me/theorems/26734c64-46dd-5fbb-bdb0-e139da28e594
-- title:
--   Permutations of paired registers factor: $P_{AB}(\pi)=P_A(\pi)\otimes P_B(\pi)$
-- statement:
--   Let $A_1,\dots,A_n$ be registers with Hilbert space $\mathbb C^d$ and $B_1,\dots,B_n$ registers with Hilbert space $\mathbb C^r$, and pair them into $A_1B_1,\dots,A_nB_n$. For every $\pi\in S_n$,
--   $$P_{AB}(\pi)=P_A(\pi)\otimes P_B(\pi),$$
--   where $P_{AB}(\pi)$ permutes the $n$ registers of $\mathbb C^d\otimes\mathbb C^r$, and $P_A(\pi)$, $P_B(\pi)$ permute the $A$ and the $B$ registers.
--
--   It reduces the symmetric subspace of $(\mathbb C^d\otimes\mathbb C^r)^{\otimes n}$ to the two Schur–Weyl decompositions (Lemma 3.2).
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 15, Proposition 2.3

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.3 (p. 15): `P_{AB}(π) = P_A(π) ⊗ P_B(π)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_3 (d r n : ℕ) (π : Equiv.Perm (Fin n)) :
    permMatrix (a := Fin d × Fin r) n π =
      pairOp (permMatrix (a := Fin d) n π) (permMatrix (a := Fin r) n π) := by sorry

end MixedTomoReduction
