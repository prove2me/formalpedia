-- Prove2me | Theorems.hex_01.hex_23.Thm_LefebvreVariations_ame_five_three
-- name    : LefebvreVariations.ame_five_three
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:18:16.49105+00:00
-- url     : https://prove2.me/theorems/0123c499-3524-4b0b-8937-421dd11c0f3a
-- title:
--   Lefebvre's variations, No. 292 — on a theme by Open Quantum Problem 35: an absolutely maximally entangled state of five qutrits exists
-- statement:
--   There is a unit vector $\psi\in(\mathbb{C}^{3})^{\otimes 5}$ that is **absolutely maximally entangled**: for every permutation $\pi$ of the 5 tensor factors, the reduced density matrix of $\pi\psi$ on its first 2 factors is maximally mixed,
--   $$
--   \operatorname{Tr}_{3,\dots,5}\,|\pi\psi\rangle\langle\pi\psi| \;=\; 3^{-2}\,\mathbb{1}_{9}.
--   $$
--   In other words, $\mathrm{AME}(5,3)$ exists: five qutrits can be arranged so that every set of 2 of them is maximally entangled with the rest.
--
--   This is the case $n=5$, $d=3$ of the question for which $(n,d)$ an $\mathrm{AME}(n,d)$ state exists, the question behind the mission target $\mathrm{AME}(12,5)$. The state is a qutrit graph state over the field F_3 with edge weights (01..34 in lexicographic order) 0,0,1,1,1,0,1,1,0,0.
--
--   **Formalization Note** The statement is `ExistsAME 5 3` in the platform definitions `Def_AME125_Defs`: `ExistsAME n d` asks for a vector `ψ : EuclideanSpace ℂ (Fin n → Fin d)` of norm $1$ such that for every `π : Equiv.Perm (Fin n)` the reduced density matrix on the first `n / 2` factors of `permuteState π ψ` equals `maximallyMixed (n/2) d`, that is $d^{-n/2}$ times the identity. Here `n / 2 = 2` and `d = 3`.
--
--   **Why this is a variation.** Variation on the open Open Quantum Problem 35 (existence of absolutely maximally entangled AME(n,d) states, mission target AME(12,5)). It is the case n = 5, d = 3, stated with the parent's own definitions (ExistsAME); a finite explicit state with a finite check over the 5! permutations, complementing the cases (4,3) and (5,2).
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Existence: A. J. Scott, Multipartite entanglement, quantum-error-correcting codes, and entangling power of quantum evolutions, Phys. Rev. A 69 (2004) 052330; W. Helwig, Absolutely maximally entangled qudit graph states, arXiv:1306.2879 (cited from memory). Origin of this statement: the case n = 5, d = 3 of Open Quantum Problem 35 of the IQOQI Vienna list, formalized in the platform theorem family OpenQuantumProblem35. Truth check: the author verified the construction by computer (rank over the base field of every adjacency block of the graph state for all bipartitions); the graph over F_3 has edge weights 0,0,1,1,1,0,1,1,0,0 in lexicographic order of pairs, each of the 10 two-party blocks has rank 2 over F_3.

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

set_option autoImplicit false

namespace LefebvreVariations

open OpenQuantumProblem35

/-- **An absolutely maximally entangled state of five qutrits.** `ExistsAME 5 3` holds: there is a unit
vector of `(ℂ^3)^{⊗5}` all of whose `2`-party reductions (for every choice of the parties kept, in
every order) are maximally mixed. It is the `n = 5`, `d = 3` instance of the problem of which
`AME(n, d)` exist (Open Quantum Problem 35 of the IQOQI Vienna list, whose mission target is the
`n = 12`, `d = 5` case). The state is a graph state over the field with three elements (qutrit graph state; Helwig, arXiv:1306.2879, and Scott, Phys. Rev. A 69 (2004) 052330, cited from memory), for which every 2|3 bipartition has a full-rank adjacency block.

**Formalization Note.** `ExistsAME`, `IsAME` and the other notions are the platform definitions
`Def_AME125_Defs` in namespace `OpenQuantumProblem35`. -/
theorem ame_five_three : ExistsAME 5 3 := by
  sorry

end LefebvreVariations
