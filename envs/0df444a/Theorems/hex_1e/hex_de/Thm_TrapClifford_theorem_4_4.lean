-- Prove2me | Theorems.hex_1e.hex_de.Thm_TrapClifford_theorem_4_4
-- name    : TrapClifford.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:20.591412+00:00
-- url     : https://prove2.me/theorems/1edef1dd-a23d-5fec-9e84-2a109da63333
-- title:
--   Theorem 4.4 — worst-case iterated product of invertible matrices from an $\varepsilon$-average-case algorithm
-- statement:
--   Let $\mathbb F_q$ be a fixed finite field, $d=d(n)\ge2$ polynomially bounded, and $\varepsilon>0$. Assume the (nonuniform) strong (dual) ring-LPN assumption. Let $A:\mathrm{GL}(n,\mathbb F_q)^d\to\mathbb F_q^{n\times n}$ be a randomized polynomial-time algorithm running in time $T(n)$ such that, for every sufficiently large $n$,
--   $$\Pr_{B_1,\dots,B_d\leftarrow\mathrm{Unif}(\mathrm{GL}(n,\mathbb F_q))}\bigl[A(B_1,\dots,B_d)=B_d\cdots B_1\bigr]\ge\varepsilon .$$
--   Then there is an algorithm that, for any $A_1,\dots,A_d\in\mathrm{GL}(n,\mathbb F_q)$, computes $A_d\cdots A_1$ with high probability, in time $\tilde O(T(n))$.
--
--   Differences from the source:
--   - reading: the strong (dual) ring-LPN assumption, nonuniform variant (footnote 6) → NonuniformStrongLPN: Conjecture 2.5 against quantum algorithms that also receive an arbitrary classical advice string depending on n; reason: footnote 6; classical advice is the variant used to hard-wire the worst-case input
--   - reading: a randomized polynomial-time algorithm running in time T(n) → a word-RAM machine that halts within T(n) steps on every valid input of size parameter n and every random tape, with T(n) ≤ (n+2)^k; reason: footnote 2's machine model; 'running in time T(n)' is a worst-case bound
--   - reading: the constructed algorithm runs in time Õ(T(n)) → it halts within C·T(n)·log₂(n+2)^K steps on every valid input and every random tape, for n ≥ N; reason: worst-case reading of the running time; the success probability is over the same truncated runs
--   - reading: with high probability → for every c, success probability ≥ 1 − n^{−c} for all n ≥ N (the algorithm and constants may depend on c); reason: the proofs repeat O(log n/ε) trials with Freivalds' test; the paper does not define the term
--   - encoding: inputs and outputs of algorithms (matrices, tableaux, circuits) → word lists: [n] followed by matrix entries row by row (field codes), tableau bits, or the word encoding of a circuit; reason: the paper fixes no encoding
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, pp. 22–23, Theorem 4.4

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic
import Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored
import Definitions.hex_93.hex_e7.Def_TrapClifford_Auth_QAS
import Definitions.hex_ce.hex_cc.Def_TrapClifford_Reduce_Defs

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Theorem 4.4** (Hhan–Lee, arXiv:2610.01848v1, pp. 22–23). Let `F_q` be a fixed finite field,
`d = d(n) ≥ 2` polynomially bounded, `ε > 0`. Assume the (nonuniform, footnote 6) strong (dual)
ring-LPN assumption. Let `A : GL(n, F_q)^d → F_q^{n×n}` be a randomized polynomial-time algorithm
running in time `T(n)` such that, for every sufficiently large `n`,
`Pr_{B₁,…,B_d ← Unif(GL(n,F_q))}[A(B₁, …, B_d) = B_d ⋯ B₁] ≥ ε`. Then there is an algorithm that,
for any `A₁, …, A_d ∈ GL(n, F_q)`, computes `A_d ⋯ A₁` with high probability (for every `c`,
failure `≤ n^{−c}` for all large `n`), in time `Õ(T(n))`. -/
theorem theorem_4_4 (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ → ℕ)
    (hd : ∀ n, 2 ≤ d n) (hdpoly : ∃ k : ℕ, ∀ n, d n ≤ (n + 2) ^ k) (ε : ℝ) (hε : 0 < ε)
    (hLPN : NonuniformStrongLPN F) (A : Machine) (T : ℕ → ℕ)
    (hA : PolyTimeAlg A (fun n => {x | ∃ Bs : Fin (d n) → Matrix (Fin n) (Fin n) F,
      (∀ i, IsUnit (Bs i).det) ∧ x = n :: d n :: encMats (List.ofFn Bs)}) T)
    (hsucc : ∃ N : ℕ, ∀ n ≥ N, ε ≤ (open Classical in
      (∑ Bs : Fin (d n) → Matrix (Fin n) (Fin n) F,
        if ∀ i, IsUnit (Bs i).det then
          (A.probWithin n (n :: d n :: encMats (List.ofFn Bs)) (T n)
            (· = encMat (List.ofFn Bs).reverse.prod)).toReal
        else 0) / (Nat.card (glMat F n) : ℝ) ^ d n)) :
    ∀ c : ℕ, ∃ (A' : Machine) (C K N : ℕ), ∀ n ≥ N,
      ∀ As : Fin (d n) → Matrix (Fin n) (Fin n) F, (∀ i, IsUnit (As i).det) →
        A'.HaltsWithin n (n :: d n :: encMats (List.ofFn As)) ⌊(C : ℝ) * T n * polylog K n⌋₊ ∧
        1 - 1 / (n : ℝ) ^ c ≤ (A'.probWithin n (n :: d n :: encMats (List.ofFn As))
          ⌊(C : ℝ) * T n * polylog K n⌋₊ (· = encMat (List.ofFn As).reverse.prod)).toReal := by sorry

end TrapClifford
