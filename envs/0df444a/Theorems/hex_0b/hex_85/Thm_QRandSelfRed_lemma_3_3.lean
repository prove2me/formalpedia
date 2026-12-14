-- Prove2me | Theorems.hex_0b.hex_85.Thm_QRandSelfRed_lemma_3_3
-- name    : QRandSelfRed.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:51.841329+00:00
-- url     : https://prove2.me/theorems/0b85344d-11d1-53fb-9317-773f1e181154
-- title:
--   Lemma 3.3 — tournament selection: output in ℒ, time O(K(n + wt v)), at most K·wt(v) entry queries, output Mv when Mv ∈ ℒ
-- statement:
--   There is a universal constant $C$ such that for every finite field, $n$, $M\in\mathbb F^{n\times n}$, $v\in\mathbb F^n$ and nonempty list $\mathcal L=(y^{(1)},\dots,y^{(K)})$: the procedure Select$(v,\mathcal L)$ (`selectProg`, which makes no oracle call) outputs `select M v ℒ` with probability one; this output is an element of $\mathcal L$; the worst-case running time is at most $C\,K(n+\mathrm{wt}(v))$; the procedure makes at most $K\,\mathrm{wt}(v)$ entry queries to $M$; and if $Mv\in\mathcal L$ the output is $Mv$.
--
--   Differences from the source:
--   - reading: running time / queries of a classical procedure → worst-case weighted count of the concrete CProg procedure in the unit-cost field-operation model (n operations per vector operation on 𝔽^n, one per sampled field element, T per oracle call, one per entry query); reason: the paper counts elementary (field) operations; the procedure is the one of the proof
--   - reading: queries to U_M → entry queries M_{ij} at classical indices (the `entry` primitive); reason: Select reads entries at classical positions; inside the coherent circuits of Lemma 4.6 these become U_M queries
--   - encoding: an explicit list (y^{(1)}, …, y^{(K)}) → a nonempty Lean list of length K; reason: the procedure starts from y^{(1)}, so K ≥ 1 is implicit
--   - encoding: "find a coordinate r on which they differ" → the least such coordinate; reason: any choice works; the least one fixes the procedure
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.3, p. 13

import Definitions.hex_c8.hex_0c.Def_QRandSelfRed_Classical

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.3 (Tournament selection)** (arXiv:2609.39823v1, Lemma 3.3, p. 13). "Given
`v ∈ 𝔽^n` and an explicit list `ℒ = (y^{(1)}, …, y^{(K)})` of vectors in `𝔽^n`, the procedure
`Select(v, ℒ)` outputs an element of `ℒ` and runs in time `O(K(n + wt(v)))`. It uses at most
`K wt(v)` queries to `U_M`. If `Mv ∈ ℒ`, then the output is `Mv`."

`selectProg v ℒ` is the procedure of the proof (p. 13) with its entry queries and operation
counts (unit-cost field operations, one per entry query); it makes no oracle call, so it is run
with a dummy oracle. It outputs `select M v ℒ` with probability one. With one universal `C`:
for every field, `n`, `M`, `v` and nonempty list `ℒ` of length `K`: the output lies in `ℒ`,
the worst-case time is `≤ C K (n + wt v)`, the worst-case number of entry queries is
`≤ K wt(v)`, and the output is `Mv` whenever `Mv ∈ ℒ`. -/
theorem lemma_3_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}
        (M : Matrix (Fin n) (Fin n) 𝔽) (v : Fin n → 𝔽) (Ls : List (Fin n → 𝔽)), Ls ≠ [] →
        (selectProg (Ans := Unit) v Ls).prob (fun _ => ()) (fun _ _ => true) M
            (· = select M v Ls) = 1 ∧
        select M v Ls ∈ Ls ∧
        ((selectProg (Ans := Unit) v Ls).cost (fun _ => ()) (fun _ _ => true) M 0 0 1 1 : ℝ) ≤
          C * (Ls.length * ((n : ℝ) + wt v)) ∧
        (selectProg (Ans := Unit) v Ls).cost (fun _ => ()) (fun _ _ => true) M 0 0 1 0 ≤
          Ls.length * wt v ∧
        (M *ᵥ v ∈ Ls → select M v Ls = M *ᵥ v) := by sorry
