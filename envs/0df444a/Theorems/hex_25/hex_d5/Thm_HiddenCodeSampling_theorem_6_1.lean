-- Prove2me | Theorems.hex_25.hex_d5.Thm_HiddenCodeSampling_theorem_6_1
-- name    : HiddenCodeSampling.theorem_6_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:52.566005+00:00
-- url     : https://prove2.me/theorems/25d5655a-bd90-5e28-ae35-0ceba391ed7f
-- title:
--   Theorem 6.1 — Fourier-decoder oracle soundness $\Pr[\text{accept}]\le O(1/n+\tau^2+(q+1)/2^{n/2})$
-- statement:
--   Fix $k\ge1$. There is a constant $C$ depending only on $k$ such that for every $n=k+m$ with $m\ge1$, every batch size $M\ge1$, every $0<\tau<1$, every invertible $T_X$, every maximum-likelihood decoder rule $D$ and every randomized classical prover making at most $q$ adaptive evaluation queries to a uniformly random $f:\mathbb F_2^n\to\{\pm1\}$ and submitting $M$ raw strings,
--
--   $$
--   \Pr[\text{MeanTest and PeakVerification accept}]\ \le\ C\Big(\frac1n+\tau^2+\frac{q+1}{2^{n/2}}\Big). \qquad (67)
--   $$
--
--   The probability is over $f$ and the prover's coins. This is the paper's main technical result: a conditional Fourier-fishing query lower bound showing that few classical queries cannot produce a batch that both spreads over many syndromes and agrees with the hidden decoder more often than chance.
--
--   Differences from the source:
--   - encoding: $n$ physical qubits with $n>k$ → $n=k+m$ with $m\ge 1$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: the same instances: every $n>k$ is $k+m$ with $m\ge1$, and $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$
--   - encoding: $f:\mathbb F_2^n\to\{+1,-1\}$ → $f$ valued in the unit group $\mathbb Z^\times=\{1,-1\}$; reason: the same functions
--   - encoding: a classical prover with random coins making at most $q$ adaptive evaluation queries → a probability vector on a finite set of coin outcomes, each selecting a deterministic adaptive query tree that makes at most $q$ queries on every oracle; reason: with finitely many query points, answers and outputs every randomized algorithm induces a distribution on finitely many such trees; no time bound is imposed, as in the paper
--   - reading: $O(\cdot)$ / $O_k(\cdot)$ (Section 2: implicit constants may depend on $k$ only) → $\exists C$ chosen after $k$ and before $m$, $M$, $\tau$, $q$, $T_X$ and the prover; reason: the paper's convention for the subscript $k$
--   - generalization: $\tau$ as in Section 6 (Theorem 6.1 fixes $0<\tau<1$ before the $O$) → $C$ does not depend on $\tau$; reason: the proof's constant does not depend on $\tau$; the statement for each fixed $\tau$ follows
--   - encoding: a batch of $M$ samples → a batch of $M\ge 1$ samples; reason: MeanTest's empirical means and PeakVerification's fraction are undefined for an empty batch
--   - generalization: the decoder $D(s)=\arg\max_\ell p_f(T_X^{-1}(\ell,s))$ with a fixed tie rule → every decoder rule that picks a maximizer for every oracle and syndrome; reason: it holds for each tie rule, in particular the fixed one
--   - generalization: Alice's private $T_X$ (Bob does not know it) → the bound holds for every fixed invertible $T_X$, and the prover is quantified after $T_X$, so it may depend on it; reason: a prover that ignores $T_X$ is one instance
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.2, p. 30 (PDF 30), Theorem 6.1, Eq. (67); proof Appendix D.2.1, pp. 43-44

import Mathlib
import Definitions.hex_50.hex_c3.Def_HiddenCodeSampling_FourierFishing

namespace HiddenCodeSampling

/-- **Theorem 6.1 (Fourier-decoder oracle soundness)** (arXiv:2510.05262v2, p. 30). Fix `k ≥ 1`.
There is a constant `C` (depending only on `k`) such that for every `m ≥ 1` (`n = k + m`), every
batch size `M ≥ 1`, every `τ ∈ (0, 1)`, every invertible `T_X`, every maximum-likelihood decoder
rule, and every randomized classical prover making at most `q` adaptive evaluation queries to the
uniformly random `f : 𝔽₂ⁿ → {±1}`, the probability of passing MeanTest and PeakVerification is at
most `C (1/n + τ² + (q + 1)/2^{n/2})` (67). -/
theorem theorem_6_1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ m M : ℕ, 1 ≤ m → 1 ≤ M → ∀ τ : ℝ, 0 < τ → τ < 1 →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)) (Dec : BoolOracle k m → (Fin m → ZMod 2) → Fin k → ZMod 2),
        IsMLDecoderRule T Dec →
        ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
          classicalAcceptProb τ T Dec P ≤
            C * (1 / ((k + m : ℕ) : ℝ) + τ ^ 2 +
              ((q : ℝ) + 1) / Real.sqrt ((2 : ℝ) ^ (k + m))) := by sorry

end HiddenCodeSampling
