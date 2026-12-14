-- Prove2me | Theorems.hex_17.hex_d2.Thm_MixedTomoReduction_proposition_2_4
-- name    : MixedTomoReduction.proposition_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:41.123009+00:00
-- url     : https://prove2.me/theorems/17d2976d-57b4-57ca-a85d-2673f1dfa3f6
-- title:
--   Partial trace of a swapped operator: $\operatorname{tr}_A(\mathrm{SWAP}_{AC}(M_{AB}\otimes I_C))=M_{CB}$
-- statement:
--   Let $M=M_{AB}$ act on $\mathbb C^d\otimes\mathbb C^r$ and let $C$ be a further register $\mathbb C^d$. Then
--   $$\operatorname{tr}_A\big(\mathrm{SWAP}_{AC}\cdot(M_{AB}\otimes(I_d)_C)\big)=M_{CB}=\operatorname{tr}_A\big((M_{AB}\otimes(I_d)_C)\cdot\mathrm{SWAP}_{AC}\big),$$
--   where $M_{CB}$ is $M$ acting on the registers $C$ and $B$: $\langle bc|M_{CB}|b'c'\rangle=\langle cb|M|c'b'\rangle$.
--
--   This is the basic tensor-network identity behind every partial-trace computation of Sections 5 and 6.
--
--   **Formalization Note** The three registers are indexed by triples $(a,b,c)$ and $M_{CB}$ by pairs $(b,c)$.
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 16, Proposition 2.4

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.4 (p. 16): `tr_A(SWAP_{AC}(M_{AB} ⊗ I_C)) = M_{CB} = tr_A((M_{AB} ⊗ I_C)SWAP_{AC})`,
registers `A, B, C` of dimensions `d, r, d`, indexed `(a, b, c)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_4 (d r : ℕ) (M : Op (Fin d × Fin r)) :
    let swapAC : Op (Fin d × Fin r × Fin d) :=
      fun x y => if x = (y.2.2, y.2.1, y.1) then 1 else 0
    let MI : Op (Fin d × Fin r × Fin d) :=
      fun x y => M (x.1, x.2.1) (y.1, y.2.1) * if x.2.2 = y.2.2 then 1 else 0
    let trA : Op (Fin d × Fin r × Fin d) → Op (Fin r × Fin d) :=
      fun X u v => ∑ i : Fin d, X (i, u) (i, v)
    let M_CB : Op (Fin r × Fin d) := fun u v => M (u.2, u.1) (v.2, v.1)
    trA (swapAC * MI) = M_CB ∧ trA (MI * swapAC) = M_CB := by sorry

end MixedTomoReduction
