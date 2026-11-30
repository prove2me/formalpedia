-- Prove2me | Theorems.hex_3f.hex_f7.Thm_LefebvreVariations_ame_six_two
-- name    : LefebvreVariations.ame_six_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:17:40.643683+00:00
-- url     : https://prove2.me/theorems/3ff773eb-9e7d-4632-8cdb-df8018a41222
-- title:
--   Lefebvre's variations, No. 289 — on a theme by Open Quantum Problem 35: an absolutely maximally entangled state of six qubits exists
-- statement:
--   There is a unit vector $\psi\in(\mathbb{C}^{2})^{\otimes 6}$ that is **absolutely maximally entangled**: for every permutation $\pi$ of the 6 tensor factors, the reduced density matrix of $\pi\psi$ on its first 3 factors is maximally mixed,
--   $$
--   \operatorname{Tr}_{4,\dots,6}\,|\pi\psi\rangle\langle\pi\psi| \;=\; 2^{-3}\,\mathbb{1}_{8}.
--   $$
--   In other words, $\mathrm{AME}(6,2)$ exists: six qubits can be arranged so that every set of 3 of them is maximally entangled with the rest.
--
--   This is the case $n=6$, $d=2$ of the question for which $(n,d)$ an $\mathrm{AME}(n,d)$ state exists, the question behind the mission target $\mathrm{AME}(12,5)$. The state is the graph state with edges 01,02,03,04,05,14,15,23,25,34 on six vertices (the adjacency block has rank 3 over F_2 for every 3|3 bipartition).
--
--   **Formalization Note** The statement is `ExistsAME 6 2` in the platform definitions `Def_AME125_Defs`: `ExistsAME n d` asks for a vector `ψ : EuclideanSpace ℂ (Fin n → Fin d)` of norm $1$ such that for every `π : Equiv.Perm (Fin n)` the reduced density matrix on the first `n / 2` factors of `permuteState π ψ` equals `maximallyMixed (n/2) d`, that is $d^{-n/2}$ times the identity. Here `n / 2 = 3` and `d = 2`.
--
--   **Why this is a variation.** Variation on the open Open Quantum Problem 35 (existence of absolutely maximally entangled AME(n,d) states, mission target AME(12,5)). It is the case n = 6, d = 2, stated with the parent's own definitions (ExistsAME); a finite explicit state with a finite check over the 6! permutations, complementing the cases (4,3) and (5,2).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Existence: A. Higuchi and A. Sudbery, How entangled can two couples get?, Phys. Lett. A 273 (2000) 213-217; M. Hein, J. Eisert and H. J. Briegel, Multiparty entanglement in graph states, Phys. Rev. A 69 (2004) 062311 (six-qubit AME graph state); A. J. Scott, Phys. Rev. A 69 (2004) 052330. (cited from memory) Origin of this statement: the case n = 6, d = 2 of Open Quantum Problem 35 of the IQOQI Vienna list, formalized in the platform theorem family OpenQuantumProblem35. Truth check: the author verified the construction by computer (rank over the base field of every adjacency block of the graph state for all bipartitions); the graph is edges 01,02,03,04,05,14,15,23,25,34.

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

set_option autoImplicit false

namespace LefebvreVariations

open OpenQuantumProblem35

/-- **An absolutely maximally entangled state of six qubits.** `ExistsAME 6 2` holds: there is a unit
vector of `(ℂ^2)^{⊗6}` all of whose `3`-party reductions (for every choice of the parties kept, in
every order) are maximally mixed. It is the `n = 6`, `d = 2` instance of the problem of which
`AME(n, d)` exist (Open Quantum Problem 35 of the IQOQI Vienna list, whose mission target is the
`n = 12`, `d = 5` case). The state is the hexacode-type 3-uniform state; it is the graph state on six vertices with edges 01,02,03,04,05,14,15,23,25,34, for which every bipartition 3|3 has a full-rank (over F_2) adjacency block (Hein–Eisert–Briegel, Phys. Rev. A 69 (2004) 062311; Higuchi–Sudbery 2000; cited from memory).

**Formalization Note.** `ExistsAME`, `IsAME` and the other notions are the platform definitions
`Def_AME125_Defs` in namespace `OpenQuantumProblem35`. -/
theorem ame_six_two : ExistsAME 6 2 := by
  sorry

end LefebvreVariations
