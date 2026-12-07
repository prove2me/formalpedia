-- Prove2me | Theorems.hex_3a.hex_f9.Thm_TrapClifford_theorem_4_8
-- name    : TrapClifford.theorem_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:37.778591+00:00
-- url     : https://prove2.me/theorems/3af9f9bd-0277-5745-ba4f-553d488b7b9a
-- title:
--   Theorem 4.8 — matrix multiplication from $\eta$-approximate (diamond) implementations of $C^{\otimes n}$
-- statement:
--   Let $\varepsilon>0$ and $\eta\in[0,1)$ be constants, and assume the quantum-secure (nonuniform) strong (dual) ring-LPN assumption. Let $A$ be a randomized polynomial-time algorithm running in time $T(n)$ that, given the signed tableau $\tau_C$ of a $2n$-qubit Clifford $C$, outputs a (possibly non-Clifford) circuit with channel $\mathcal G_C$ on $2n^2$ qubits such that, for every sufficiently large $n$,
--   $$\Pr_{C\leftarrow\mathrm{Unif}(\mathrm{Cliff}(2n)),\,A}\Bigl[\tfrac12\|\mathcal G_C-\mathcal U_{C^{\otimes n}}\|_\diamond\le\eta\Bigr]\ge\varepsilon,\qquad\mathcal U_V(\rho)=V\rho V^\dagger .$$
--   Then there is a quantum algorithm that, for any $A,B\in\mathbb F_2^{n\times n}$, computes $AB$ with high probability in time $\tilde O(T(n))$.
--
--   Differences from the source:
--   - reading: the strong (dual) ring-LPN assumption, nonuniform variant (footnote 6) → NonuniformStrongLPN: Conjecture 2.5 against quantum algorithms that also receive an arbitrary classical advice string depending on n; reason: footnote 6; classical advice is the variant used to hard-wire the worst-case input
--   - reading: a randomized polynomial-time algorithm running in time T(n) → a word-RAM machine that halts within T(n) steps on every valid input of size parameter n and every random tape, with T(n) ≤ (n+2)^k; reason: footnote 2's machine model; 'running in time T(n)' is a worst-case bound
--   - reading: the constructed algorithm runs in time Õ(T(n)) → it halts within C·T(n)·log₂(n+2)^K steps on every valid input and every random tape, for n ≥ N; reason: worst-case reading of the running time; the success probability is over the same truncated runs
--   - reading: with high probability → for every c, success probability ≥ 1 − n^{−c} for all n ≥ N (the algorithm and constants may depend on c); reason: the proofs repeat O(log n/ε) trials with Freivalds' test; the paper does not define the term
--   - encoding: inputs and outputs of algorithms (matrices, tableaux, circuits) → word lists: [n] followed by matrix entries row by row (field codes), tableau bits, or the word encoding of a circuit; reason: the paper fixes no encoding
--   - reading: signed Clifford tableau τ_D; D ← Unif(C̄_n) → the bits of a signed tableau in the set of tableaux of Clifford unitaries; average over its uniform law; reason: Remark 2.3; C̄_n is represented by signed tableaux
--   - reading: a (possibly non-Clifford) circuit with channel G_C on 2n² qubits → a circuit over {X, H, P, T, CX} on N ≥ 2n² qubits; G_C starts the extra qubits in |0⟩ and traces them out; reason: every channel is realized this way (Stinespring) up to the gate set
--   - reading: a quantum algorithm in time Õ(T(n)) → a QAlg whose runs within total budget C T(n) log₂(n+2)^K output AB with probability ≥ 1 − n^{−c}; reason: the reduction runs A classically, one quantum stage and classical verification
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 25, Theorem 4.8

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored
import Definitions.hex_ce.hex_cc.Def_TrapClifford_Reduce_Defs

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Theorem 4.8** (Hhan–Lee, arXiv:2610.01848v1, p. 25). Let `ε > 0` and `η ∈ [0, 1)` be
constants and assume the quantum-secure (nonuniform, footnote 6) strong (dual) ring-LPN
assumption. Let `A` be a randomized polynomial-time algorithm running in time `T(n)` that, given
the signed tableau `τ_C` of a `2n`-qubit Clifford `C`, outputs a (possibly non-Clifford) circuit
with channel `G_C` on `2n²` qubits such that, for every sufficiently large `n`,
`Pr_{C ← Unif(Cliff(2n)), A}[½‖G_C − U_{C^{⊗n}}‖_⋄ ≤ η] ≥ ε`, where `U_V(ρ) = VρV†`. Then there is
a quantum algorithm that, for any `A, B ∈ F₂^{n×n}`, computes `AB` with high probability in time
`Õ(T(n))`. -/
theorem theorem_4_8 (ε η : ℝ) (hε : 0 < ε) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hLPN : NonuniformStrongLPN (ZMod 2)) (A : Machine) (T : ℕ → ℕ)
    (hA : PolyTimeAlg A (fun n => {x | ∃ τ ∈ cliffTab (2 * n), x = n :: encTableau τ}) T)
    (hsucc : ∃ N : ℕ, ∀ n ≥ N, ε ≤ (open Classical in
      (∑ τ ∈ Finset.univ.filter (· ∈ cliffTab (2 * n)),
        (A.probWithin n (n :: encTableau τ) (T n) (fun o =>
          ∃ Q : QCircuit, decodeVia QCircuit.encode o = some Q ∧ n * (2 * n) ≤ Q.nq ∧
            HalfDiamondLE (ancKraus Q (n * (2 * n)))
              (fun _ : Unit => tensorPow (tabUnitary τ) n) η)).toReal) /
        (Nat.card (cliffTab (2 * n)) : ℝ))) :
    ∀ c : ℕ, ∃ (A' : QAlg) (C K N : ℕ), ∀ n ≥ N, ∀ X Y : Matrix (Fin n) (Fin n) (ZMod 2),
      1 - 1 / (n : ℝ) ^ c ≤ (A'.probWithin n ⌊(C : ℝ) * T n * polylog K n⌋₊
        (n :: (encMat X ++ encMat Y)) (· = encMat (X * Y))).toReal := by sorry

end TrapClifford
