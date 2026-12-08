-- Prove2me | Theorems.hex_12.hex_36.Thm_QRandSelfRed_lemma_3_7
-- name    : QRandSelfRed.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:45.799171+00:00
-- url     : https://prove2.me/theorems/12364547-9a09-5428-82a9-de24bd2af71b
-- title:
--   Lemma 3.7 — one-sided coherent OR and measured search over N items in time Õ(C_B √N log(1/η))
-- statement:
--   There is a universal constant $C$ such that for every $N\ge1$, number $w$ of work qubits with flag qubit $f$, and $0<\eta<1$, there is one circuit (with a flag wire and an item register of $\lceil\log_2N\rceil$ qubits, using a reversible flagging procedure $B$ and $B^\dagger$ only as black boxes, fixed before $B$, $P$ and $C_B$) such that for every family of unitaries $B_u$ ($u\in[N]$) and every $P:[N]\to\{0,1\}$ with $\Pr[B(u)=1]=0$ when $P(u)=0$ and $\Pr[B(u)=1]\ge2/3$ when $P(u)=1$, run from $|0\cdots0\rangle$: if no item is marked the flag has probability zero (amplitude zero); if some item is marked the flag is $1$ with probability $\ge1-\eta$, and measuring flag and item register gives flag $1$ and a marked item with probability $\ge1-\eta$ (so the measured search returns a marked item with probability $\ge1-\eta$, and Fail with probability one when none is marked); and for every cost $C_B\ge\max(1,w)$ per use of $B$ or $B^\dagger$, the running time is at most $C\,C_B\sqrt N\log_2(2/\eta)(\log_2(2+N+1/\eta))^C$.
--
--   Differences from the source:
--   - encoding: a finite set 𝒰 of size N → [N] with N ≥ 1, items in binary on ⌈log₂ N⌉ qubits; reason: any finite set is in bijection with [N]; the search is over a nonempty set
--   - reading: a reversible quantum flagging procedure B with Pr[B(u) = 1] → an item-controlled unitary |u⟩|γ⟩ ↦ |u⟩B_u|γ⟩ on w work qubits (identity on item codes ≥ N), used through query gates for B and B†; Pr[B(u) = 1] = ‖Π_flag B_u|0⟩‖²; reason: the proof applies B coherently to a superposition of items and needs the item register preserved for the measured version
--   - reading: cost C_B of B → each use of B or B† costs C_B, with C_B ≥ max(1, w); reason: a procedure acting on w work qubits costs at least w (it must initialize them); the reflections of the amplification act on these qubits
--   - reading: the factor log(1/η) with η ∈ (0,1) → log₂(2/η) = 1 + log₂(1/η); reason: log(1/η) → 0 as η → 1 while any procedure makes at least one query; the additive 1 is the usual convention and changes nothing for η ≤ 1/2
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.7, p. 17

import Definitions.hex_70.hex_23.Def_QRandSelfRed_Flagging

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.7** (arXiv:2609.39823v1, Lemma 3.7, p. 17). "Let `𝒰` be a finite set of size `N`,
and let `P : 𝒰 → {0, 1}`. Suppose there is a reversible quantum flagging procedure `B` of cost
`C_B` such that `Pr[B(u) = 1] = 0` if `P(u) = 0`, and `Pr[B(u) = 1] ≥ 2/3` if `P(u) = 1`. Then,
for every `η ∈ (0, 1)`, there is a coherent flagging circuit `B_search(η)` with the following
guarantees. If `P(u) = 0` for every `u ∈ 𝒰`, then the flag has amplitude zero. If `P(u) = 1` for
at least one `u ∈ 𝒰`, then the flag is equal to 1 with probability at least `1 − η`. The running
time is `Õ(C_B √N log(1/η))`. Furthermore, if we measure the flag and the item register at the
end, then we get a measured search procedure: it returns a marked element with probability at
least `1 − η`, if one exists, and returns Fail with probability one if no marked element exists."

`𝒰 = [N]` with items in binary on `⌈log₂ N⌉` qubits; `B` is the item-controlled unitary
`|u⟩|γ⟩ ↦ |u⟩B_u|γ⟩` with `w` work qubits, flag qubit `f` (`flagOracle`), used as a black box in
the second oracle slot (`B` and `B†`). With one universal `C`: for every `N ≥ 1`, `w`, `f` and
`0 < η < 1` there is one circuit (fixed before `B`, `P`, `C_B`) with a flag wire and an item
register such that for every family of unitaries `B_u` and every `P` with the one-sided
hypothesis, run from `|0…0⟩`: the flag has probability `0` if no item is marked; the flag is `1`
with probability `≥ 1 − η`, and (flag `1` and the item register holds a marked item) with
probability `≥ 1 − η`, if some item is marked; and for every cost `C_B ≥ max(1, w)` of `B` the
running time (elementary gates plus `C_B` per use of `B` or `B†`) is
`≤ C C_B √N log₂(2/η) (log₂(2 + N + 1/η))^C`. -/
theorem lemma_3_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N w : ℕ) (f : Fin w) (η : ℝ), 1 ≤ N → 0 < η → η < 1 →
        ∃ (W : ℕ) (item : Fin (Nat.clog 2 N) ↪ Fin W) (flag : Fin W)
          (Cc : Circ W Empty (Fin (Nat.clog 2 N) ⊕ Fin w)),
          flag ∉ Set.range item ∧ Cc.nM = 0 ∧
          (∀ CB : ℕ, w ≤ CB → 1 ≤ CB →
            (Cc.time CB : ℝ) ≤ C * CB * Real.sqrt N * logInv η * polylog C ((N : ℝ) + 1 / η)) ∧
          ∀ (B : Fin N → Matrix (Fin w → Bool) (Fin w → Bool) ℂ) (P : Fin N → Bool),
            (∀ u, B u ∈ Matrix.unitaryGroup (Fin w → Bool) ℂ) →
            (∀ u, P u = false → flagProbB B f u = 0) →
            (∀ u, P u = true → flagProbB B f u ≥ 2 / 3) →
            ((∀ u, P u = false) →
              outProb (Circ.run 1 (flagOracle N (Nat.clog 2 N) w B) Cc (zeroStr W))
                (fun s => s flag = true) = 0) ∧
            ((∃ u, P u = true) →
              outProb (Circ.run 1 (flagOracle N (Nat.clog 2 N) w B) Cc (zeroStr W))
                (fun s => s flag = true) ≥ 1 - η) ∧
            ((∃ u, P u = true) →
              outProb (Circ.run 1 (flagOracle N (Nat.clog 2 N) w B) Cc (zeroStr W))
                (fun s => s flag = true ∧
                  ∃ u : Fin N, P u = true ∧ ∀ j, s (item j) = binCode (Nat.clog 2 N) u j) ≥
                1 - η) := by sorry
