-- Prove2me | Theorems.hex_46.hex_d1.Thm_HiddenCodeSampling_eq_73
-- name    : HiddenCodeSampling.eq_73
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:48.876511+00:00
-- url     : https://prove2.me/theorems/46d1edb2-24ed-5dd4-b017-ca8224b5dbb1
-- title:
--   Eq. (73) — public decoder, hidden code: acceptance $O_k(1/n+\tau^2+q^2/2^n)$, honest $1-o(1)$ in polynomial time
-- statement:
--   Fix $k\ge1$; write $n=k+m$ and $N=2^n$. In the Section 6.4 model ($H\in\mathbb F_2^{m\times k}$ fixed and public; $T_X$ uniformly random among invertible matrices and $g$ uniformly random, both private; $f$ by (69); Bob receives $C_Z$, $H$ and oracle access to $f$):
--
--   1. honest samples satisfy $\ell=H^{\mathsf T}s$ whenever $T_Xx=(\ell,s)$ (the Fourier identity (115));
--   2. the public decoder $D(s)=H^{\mathsf T}s$ takes at most $kn$ XOR operations;
--   3. Alice's per-sample work — the parities $z\cdot x$ of the $n(n+1)/2$ checks with $1\le|z|\le2$ and the $k$ bits $\ell+H^{\mathsf T}s$, which include computing $T_Xx$ — takes at most $3n^2$ XOR operations, and she accepts a batch of $M\ge1$ samples iff $\big|\sum_i(-1)^{z\cdot x_i}\big|\le\tau M$ for every check and at least $\frac{4}{3\cdot2^k}M$ samples have $\ell_i+H^{\mathsf T}s_i=0$;
--   4. there is a constant $C$ depending only on $k$ such that for every $m\ge1$, $M\ge1$, $\tau$, every public $H$ and every randomized classical prover making at most $q$ adaptive evaluation queries,
--   $$
--   \Pr_{T_X,g,\text{coins}}[\text{accept}]\ \le\ C\Big(\frac1n+\tau^2+\frac{q^2}{2^n}\Big); \qquad (73)
--   $$
--   5. each honest sample uses one coherent query and $2n+1$ gates, and there is $C_0$ such that for every $C\ge C_0$, with $\tau=1/n$ and $M=\lceil Cn^2\log n\rceil$, honest Bob passes with probability $1-o(1)$, uniformly in $H$;
--   6. for every $p_0>0$ there are $c>0$ and $n_0$ such that for $n\ge n_0$ and $\tau=1/n$, a classical prover passing with probability at least $p_0$ makes at least $c\,2^{n/2}$ queries.
--
--   This model keeps the code and the coordinate map private while making the decoding rule public and efficient, closer to the square-torus scheme of Section 4.
--
--   Differences from the source:
--   - encoding: $n$ physical qubits with $n>k$ → $n=k+m$ with $m\ge 1$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: the same instances: every $n>k$ is $k+m$ with $m\ge1$, and $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$
--   - encoding: $f:\mathbb F_2^n\to\{+1,-1\}$ → $f$ valued in the unit group $\mathbb Z^\times=\{1,-1\}$; reason: the same functions
--   - encoding: a classical prover with random coins making at most $q$ adaptive evaluation queries → a probability vector on a finite set of coin outcomes, each selecting a deterministic adaptive query tree that makes at most $q$ queries on every oracle; reason: with finitely many query points, answers and outputs every randomized algorithm induces a distribution on finitely many such trees; no time bound is imposed, as in the paper
--   - reading: 'The decoder D(s) = H^T s is now public and takes O(kn) time' → at most $k\cdot n$ XOR instructions of a linear program; reason: an explicit operation count with constant $1$
--   - reading: 'Alice's verification is also polynomial time' (Appendix D.4: $T_Xx$ in $O(n^2)$, $H^{\mathsf T}s$ in $O(kn)$, the MeanTest checks in polynomial time) → her per-sample $\mathbb F_2$-linear work takes at most $3n^2$ XOR instructions, and acceptance is a threshold test on the resulting bits; reason: an explicit operation count for the computations the paper lists; the remaining work is counting $M(n(n+1)/2+1)$ bits
--   - reading: $O(\cdot)$ / $O_k(\cdot)$ (Section 2: implicit constants may depend on $k$ only) → $\exists C$ chosen after $k$ and before $m$, $M$, $\tau$, $q$, $T_X$ and the prover; reason: the paper's convention for the subscript $k$
--   - encoding: a batch of $M$ samples → a batch of $M\ge 1$ samples; reason: MeanTest's empirical means and PeakVerification's fraction are undefined for an empty batch
--   - reading: $M=Cn^2\log n$ with a sufficiently large constant $C$ → $\exists C_0\ \forall C\ge C_0$, $M=\lceil C n^2\ln n\rceil$; reason: 'sufficiently large'; the ceiling makes $M$ an integer and the base of the logarithm only rescales $C$
--   - reading: honest Bob passes with probability $1-o(1)$ (as $n\to\infty$, $k$ fixed) → for every $\varepsilon>0$ there is $m_0$ such that for all $m\ge m_0$ and every private choice the acceptance probability is at least $1-\varepsilon$; reason: the definition of $o(1)$, uniform over the private choice as the proof's bounds are
--   - encoding: the standard oracle $O_f$ with the answer qubit in $|-\rangle$, followed by an $X$-basis measurement → the phase oracle $U_f|v\rangle=f(v)|v\rangle$, and a Hadamard layer followed by a computational-basis measurement; reason: the paper states that $O_f$ with the answer qubit in $|-\rangle$ implements $U_f$ (p. 29); the measurement statistics are identical
--   - reading: honest Bob uses $M$ coherent queries and polynomial time → honest acceptance is defined from $M$ independent runs of an explicit circuit ($n$ Hadamards, one phase-oracle call, $n$ Hadamards, computational-basis measurement) and the statement records that this circuit makes exactly one oracle call and has $2n+1$ gates; reason: the paper's circuit (59)-(60) with its cost counted explicitly
--   - reading: classical Bob needs $\Omega(2^{n/2})$ queries to pass with constant probability → for every $p_0>0$ there are $c>0$ and $m_0$ such that for $m\ge m_0$, $\tau=1/n$, every batch size, private choice and $q$-query prover, $\Pr[\text{accept}]\ge p_0$ implies $q\ge c\,2^{n/2}$; reason: the definition of $\Omega$ for a fixed success probability
--   - generalization: the classical lower bound at $M=Cn^2\log n$ → the classical lower bound for every batch size $M\ge1$; reason: the soundness bound behind it is uniform in $M$; $M=\lceil Cn^2\ln n\rceil$ is one instance
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.4, pp. 32-33 (PDF 32-33), Eq. (72)-(73); Appendix D.4, pp. 47-48, Eq. (122)-(124)

import Mathlib
import Definitions.hex_60.hex_33.Def_HiddenCodeSampling_StructuredOracles

namespace HiddenCodeSampling

open Classical in
/-- **Eq. (73) (Section 6.4, a public decoder and a hidden code)** (arXiv:2510.05262v2, pp. 32–33;
proof in Appendix D.4). Fix `k ≥ 1`; `n = k + m`, `N = 2ⁿ`.

1. Honest samples satisfy `ℓ = H^T s` whenever `T_X x = (ℓ, s)` (the Fourier identity (115));
2. the public decoder `D(s) = H^T s` takes at most `k n` XOR operations;
3. Alice's per-sample work — the `n(n+1)/2` MeanTest parities and the `k` bits `ℓ + H^T s` — takes at
   most `3n²` XOR operations, and her decision is a threshold test on these bits;
4. (73) there is `C` such that for every `m ≥ 1`, `M ≥ 1`, `τ`, every fixed public `H` and every
   randomized classical prover making at most `q` adaptive queries,
   `Pr_{T_X, g, coins}[accept] ≤ C (1/n + τ² + q²/2ⁿ)`;
5. with `τ = 1/n` and `M = ⌈C n² log n⌉` for every `C ≥ C₀`, honest Bob passes with probability
   `1 − o(1)`, uniformly in `H`, using one coherent query and `2n + 1` gates per sample;
6. passing with probability at least `p₀ > 0` at `τ = 1/n` forces `q ≥ c 2^{n/2}` for large `n`. -/
theorem eq_73 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
        (g : (Fin m → ZMod 2) → ℤˣ) (x : RawVec k m),
        fourierProb (structOracle T H g) x ≠ 0 → labelOf T x = linDecoder H (syndOf T x)) ∧
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin k) (ZMod 2)), LinComputable (linDecoder H) (k * (k + m))) ∧
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2)),
        LinComputable (aliceFeatures T H) (3 * (k + m) ^ 2)) ∧
    (∀ (m M : ℕ), 1 ≤ M → ∀ (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2))
        (H : Matrix (Fin m) (Fin k) (ZMod 2)) (xs : Fin M → RawVec k m),
        Accepts τ T (linDecoder H) xs ↔
          ((∀ z : LowChecks (k + m),
              |∑ i, chi (aliceFeatures T H (xs i) (Sum.inl z))| ≤ τ * (M : ℝ)) ∧
           4 / (3 * (2 : ℝ) ^ k) * (M : ℝ) ≤
             ((Finset.univ.filter fun i => ∀ j, aliceFeatures T H (xs i) (Sum.inr j) = 0).card : ℝ))) ∧
    (∃ C : ℝ, ∀ m M : ℕ, 1 ≤ m → 1 ≤ M → ∀ (τ : ℝ) (H : Matrix (Fin m) (Fin k) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        classicalAcceptProbPD τ H P ≤
          C * (1 / ((k + m : ℕ) : ℝ) + τ ^ 2 + (q : ℝ) ^ 2 / (2 : ℝ) ^ (k + m))) ∧
    (∀ n : ℕ, oracleCalls (honestCircuit n) = 1 ∧ (honestCircuit n).length = 2 * n + 1) ∧
    (∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ H : Matrix (Fin m) (Fin k) (ZMod 2),
        1 - ε ≤ honestAcceptProbPD (sampleSize C (k + m)) (1 / ((k + m : ℕ) : ℝ)) H) ∧
    (∀ p₀ : ℝ, 0 < p₀ → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : ℕ, 1 ≤ M →
      ∀ (H : Matrix (Fin m) (Fin k) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        p₀ ≤ classicalAcceptProbPD (1 / ((k + m : ℕ) : ℝ)) H P →
        c * Real.sqrt ((2 : ℝ) ^ (k + m)) ≤ (q : ℝ)) := by sorry

end HiddenCodeSampling
