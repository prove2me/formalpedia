-- Prove2me | Theorems.hex_33.hex_6b.Thm_QRandSelfRed_lemma_3_8
-- name    : QRandSelfRed.lemma_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:05.180763+00:00
-- url     : https://prove2.me/theorems/336b1aab-0f07-5904-aa63-60d1ec583288
-- title:
--   Lemma 3.8 — restricted verification of y = Mv for s-sparse v: one-sided, time Õ(n + (n/κ)^{3/2} + s√(nκ)), Õ(s√(nκ)) U_M-queries
-- statement:
--   There is a universal constant $C$ such that for every finite field $\mathbb F$ ($q=|\mathbb F|$), $n$, $\kappa\in[n]$, $s$ and $0<\eta<1$ there is one circuit (with its layout, input registers for a list $J$ of $s$ indices, the values $(v_j)_{j\in J}$ and $y$, and a reject flag outside them; using $U_M$ only; fixed before $M$) with at most $C\,s\sqrt{n\kappa}\,(\log_2(2+n+q+1/\eta))^C$ queries to $U_M$ and running time at most $C\,\Psi(n,s,\kappa)(\log_2(2+n+q+1/\eta))^C$, $\Psi(n,s,\kappa)=n+(n/\kappa)^{3/2}+s\sqrt{n\kappa}$, such that for every $M$, every list $J$ of $s$ distinct indices, all values and every $y$, run on the input basis state, with $v=\sum_iv_{J_i}e_{J_i}$: if $y=Mv$ the reject flag has probability (amplitude) zero, and if $y\ne Mv$ it is $1$ with probability $\ge1-\eta$.
--
--   Differences from the source:
--   - reading: a verifier Verify^M_κ(J, (v_j)_{j∈J}, y; η) for given J, v, y → one circuit for all inputs with |J| = s, the input (J, v_J, y) held in input registers; reason: Lemma 4.6 calls the verifier coherently on a superposition of leaves; one circuit per instance follows
--   - encoding: J ⊆ [n] with s = |J| and v supported on J → an injective list J : Fin s ↪ [n] with values vals, v = Σ_i vals_i e_{J_i}; reason: every (J, v) arises this way
--   - reading: standard uniform quantum oracle circuit model with U_M, U_𝒪 (Section 3.4) → circuits of arbitrary one- and two-qubit unitaries and query gates on bit registers (field and index encodings chosen by the algorithm, identity on non-code strings), measurements deferred to the end, classical randomness as a uniform seed over finitely many circuits; time = elementary gates + U_M queries + T per U_𝒪 query; reason: the paper's model up to constant factors (deferred measurement); the field is a public parameter and a standard representation of it is part of the algorithm
--   - reading: every O(·), Õ(·) and the exponent O(log(1/ε)) → one universal constant C > 0 chosen before every parameter: Õ(f) ≤ C·f·(log₂(2 + X))^C with X the sum of the parameters whose logarithms are hidden, and (q/ε)^{O(log 1/ε)} ≤ (q/ε)^{C·log₂(1/ε)}; reason: Section 3 (p. 12): Õ hides polylogarithmic factors in n, q, 1/ε and the inverse error parameters; universal constants are the paper's convention
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Lemma 3.8, p. 18

import Definitions.hex_9a.hex_e4.Def_QRandSelfRed_Oracle

namespace QRandSelfRed

open Matrix

/-- **Lemma 3.8 (Restricted verification)** (arXiv:2609.39823v1, Lemma 3.8, p. 18). "Let
`J ⊆ [n]`, let `s = |J|`, and let `v ∈ 𝔽^n` be supported on `J`. Suppose the values `(v_j)_{j∈J}`
are given explicitly. For every `κ ∈ [n]` and every error parameter `η ∈ (0, 1)`, there is a
one-sided quantum flagging verifier `Verify^M_κ(J, (v_j)_{j∈J}, y; η)` with the following
guarantees. If `y = Mv`, then the reject flag has amplitude zero. If `y ≠ Mv`, then the reject
flag is equal to 1 with probability at least `1 − η`. Its running time is
`Õ(n + (n/κ)^{3/2} + s√(nκ))`, and it uses `Õ(s√(nκ))` queries to `U_M`. Equivalently,
measuring the flag gives an equality test which always accepts when `y = Mv` and rejects with
probability at least `1 − η` when `y ≠ Mv`."

With one universal `C`: for every field, `n`, `κ ∈ [n]`, `s` and `η ∈ (0,1)` there is one
circuit (fixed before `M`; with its layout, input registers for `J` as `s` indices, the values
`v_{J_i}`, and `y`, and a reject flag outside them) using only `U_M`, with at most
`C s √(nκ) polylog` queries to `U_M` and running time `≤ C Ψ(n, s, κ) polylog`
(`Ψ(n, s, κ) = n + (n/κ)^{3/2} + s√(nκ)`, `polylog = (log₂(2 + n + q + 1/η))^C`), such that for
every `M`, every list `J` of `s` distinct indices, all values and every `y`, run on the input
basis state: the flag has probability `0` if `y = Mv` and `≥ 1 − η` if `y ≠ Mv`, where
`v = Σ_i vals_i e_{J_i}`. -/
theorem lemma_3_8 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] (n κ s : ℕ) (η : ℝ),
        1 ≤ κ → κ ≤ n → 0 < η → η < 1 →
        ∃ (L : FieldLayout 𝔽 n) (W : ℕ)
          (inp : ((Fin s × Fin L.l) ⊕ (Fin s × Fin L.k)) ⊕ (Fin n × Fin L.k) ↪ Fin W)
          (flag : Fin W) (Cc : Circ W (MWires L) (OWires L)),
          flag ∉ Set.range inp ∧ Cc.nO = 0 ∧
          (Cc.nM : ℝ) ≤ C * s * Real.sqrt ((n : ℝ) * κ) *
            polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / η) ∧
          (Cc.time 0 : ℝ) ≤ C * Psi n s κ * polylog C ((n : ℝ) + Fintype.card 𝔽 + 1 / η) ∧
          ∀ (M : Matrix (Fin n) (Fin n) 𝔽) (J : Fin s ↪ Fin n) (vals : Fin s → 𝔽)
            (y : Fin n → 𝔽),
            (y = M *ᵥ (fun j => ∑ i, if J i = j then vals i else 0) →
              outProb (Circ.run (UMmat L M) 1 Cc (loadStr inp
                (Sum.elim (Sum.elim (fun p => L.ienc (J p.1) p.2) (fun p => L.fenc (vals p.1) p.2))
                  (encVec L y)))) (fun s => s flag = true) = 0) ∧
            (y ≠ M *ᵥ (fun j => ∑ i, if J i = j then vals i else 0) →
              outProb (Circ.run (UMmat L M) 1 Cc (loadStr inp
                (Sum.elim (Sum.elim (fun p => L.ienc (J p.1) p.2) (fun p => L.fenc (vals p.1) p.2))
                  (encVec L y)))) (fun s => s flag = true) ≥ 1 - η) := by sorry
