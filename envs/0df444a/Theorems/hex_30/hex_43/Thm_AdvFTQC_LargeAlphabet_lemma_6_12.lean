-- Prove2me | Theorems.hex_30.hex_43.Thm_AdvFTQC_LargeAlphabet_lemma_6_12
-- name    : AdvFTQC.LargeAlphabet.lemma_6_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:27.511816+00:00
-- url     : https://prove2.me/theorems/30431cc5-51e8-5abf-8f07-51b3b7a63141
-- title:
--   Lemma 6.12 ([Bat68]) — every permutation of $[2]^s$ by $O(s^2)$ layers of Swap gates along single coordinates
-- statement:
--   There is an absolute constant $C$ such that: for $s\in\mathbb N$, $S=[2]^s$ and every permutation $\pi:S\to S$, there is a circuit $\mathcal Q$ acting on (q-dimensional) qudits labelled by $S$, using time $T\le Cs^2$ and gate set $\{\mathrm{Swap}\}$, that implements $\pi$: $\mathcal Q(|x\rangle\langle x'|)=|\pi(x)\rangle\langle\pi(x')|$. Furthermore, for every time step $t\in[T]$ there is $i(t)\in[s]$ such that every Swap gate in $\mathcal Q_t$ acts on a pair of qudits whose labels differ only in coordinate $i(t)$.
--
--   **Formalization Note** The circuit is given by its time steps, each a list of pairwise disjoint pairs of distinct qudits, and $\mathcal Q(\cdot)$ is the composition of the layers of Swap channels (`swapCircuitSup`). $\pi(x)$ is the configuration in which the value $x_v$ of qudit $v$ sits at qudit $\pi(v)$, i.e. `relabelSup π`. The field $\mathbb F_q$ is arbitrary.
--
--   Differences from the source:
--   - encoding: T ≤ O(s²) → ∃ C > 0 (before all other quantifiers) with T ≤ C s²; reason: an O-bound with a uniform constant
--   - encoding: a circuit over the gate set {Swap} and its superoperator Q(·) → the list of Swap pairs per time step (pairwise disjoint, distinct qudits) and the composed channel swapCircuitSup; reason: a circuit over {Swap} is determined by these pairs; Swap is not in the gate set G, so no Circuit structure is needed
--   - reading: Q(|x⟩⟨x'|) = |π(x)⟩⟨π(x')| → swapCircuitSup layers = relabelSup π (the value of qudit v moves to qudit π(v)); reason: π permutes qudit labels; since π ranges over all permutations, the other convention gives the same statement
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 6.12, p. 69

import Mathlib
import Definitions.hex_dc.hex_7a.Def_AdvFTQC_LargeAlphabet_Compilation

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-- **Lemma 6.12** ([Bat68]; arXiv:2608.16857v2, p. 69). There is an absolute constant `C` such that
for every `s ∈ ℕ`, `S = [2]^s` and every permutation `π : S → S`, there is a circuit `Q` acting on
qudits labelled by `S` (of any prime power dimension `q`) using time `T ≤ C s²` and gate set
`{Swap}` that implements `π`: `Q(|x⟩⟨x'|) = |π(x)⟩⟨π(x')|`, where `π(x)` carries the value `x_v` of
qudit `v` to qudit `π(v)`. Furthermore, for every time step `t` there is `i(t) ∈ [s]` such that every
`Swap` gate of `Q_t` acts on a pair of qudits whose labels differ only in coordinate `i(t)`.
The circuit is given by its time steps, each a list of pairwise disjoint pairs of distinct qudits. -/
theorem lemma_6_12 : ∃ C : ℝ, 0 < C ∧
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (s : ℕ)
      (π : Equiv.Perm (Fin s → Fin 2)),
      ∃ (T : ℕ) (layers : Fin T → List ((Fin s → Fin 2) × (Fin s → Fin 2))),
        (T : ℝ) ≤ C * (s : ℝ) ^ 2 ∧
        (∀ t, (∀ p ∈ layers t, p.1 ≠ p.2) ∧
          (layers t).Pairwise fun p p' => p.1 ≠ p'.1 ∧ p.1 ≠ p'.2 ∧ p.2 ≠ p'.1 ∧ p.2 ≠ p'.2) ∧
        (∀ t, ∃ i : Fin s, ∀ p ∈ layers t, ∀ i' : Fin s, i' ≠ i → p.1 i' = p.2 i') ∧
        (swapCircuitSup layers : SupOp F (Fin s → Fin 2) (Fin s → Fin 2)) = relabelSup π := by sorry

end AdvFTQC.LargeAlphabet
