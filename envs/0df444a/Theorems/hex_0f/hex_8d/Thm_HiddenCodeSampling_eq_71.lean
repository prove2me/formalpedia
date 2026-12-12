-- Prove2me | Theorems.hex_0f.hex_8d.Thm_HiddenCodeSampling_eq_71
-- name    : HiddenCodeSampling.eq_71
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:40.91848+00:00
-- url     : https://prove2.me/theorems/0f8d98f1-6793-5635-8bb1-4682ce88fc45
-- title:
--   Eq. (70)-(71) — hidden-shift oracle: $D(s)=H^{\mathsf T}s$, classical acceptance $O_k(1/n+\tau^2+q^2/2^n)$
-- statement:
--   Fix $k\ge1$; write $n=k+m$ and $N=2^n$. In the Section 6.3 model ($T_X$ fixed, $H\in\mathbb F_2^{m\times k}$ and $g:\mathbb F_2^m\to\{\pm1\}$ uniformly random and private, $f(v)=g(u+Hb)$ with $(b,u)=(T_X^{-1})^{\mathsf T}v$):
--
--   1. Fourier sampling from $f$ produces only outcomes whose labels $T_Xx=(\ell,s)$ satisfy $\ell=H^{\mathsf T}s$;
--   2. hence $D(s)=H^{\mathsf T}s$ is a maximum-likelihood decoder (70);
--   3. Alice computes $D(s)$ with at most $kn$ XOR operations;
--   4. there is a constant $C$ depending only on $k$ such that for every $m\ge1$, $M\ge1$, $\tau$, every $T_X$ (the code and $T_X$ may be public) and every randomized classical prover making at most $q$ adaptive evaluation queries,
--   $$
--   \Pr_{H,g,\text{coins}}[\text{accept}]\ \le\ C\Big(\frac1n+\tau^2+\frac{q^2}{2^n}\Big); \qquad (71)
--   $$
--   5. there is $C_0$ such that for every $C\ge C_0$, with $\tau=1/n$ and $M=\lceil Cn^2\log n\rceil$, honest Bob passes with probability $1-o(1)$, uniformly in $T_X$;
--   6. for every $p_0>0$ there are $c>0$ and $n_0$ such that for $n\ge n_0$ and $\tau=1/n$, a classical prover passing with probability at least $p_0$ makes at least $c\,2^{n/2}$ queries.
--
--   The structured oracle gives Alice an efficient decoder while keeping an exponential quantum–classical query separation.
--
--   Differences from the source:
--   - encoding: $n$ physical qubits with $n>k$ → $n=k+m$ with $m\ge 1$; raw strings `Fin (k+m) → ZMod 2`, $T_X\in GL_{k+m}(\mathbb F_2)$, $\ell$ = first $k$ and $s$ = last $m$ bits of $T_Xx$; reason: the same instances: every $n>k$ is $k+m$ with $m\ge1$, and $C_X=T_X^{-1}(\mathbb F_2^k\times 0)$ is determined by $T_X$
--   - encoding: $f:\mathbb F_2^n\to\{+1,-1\}$ → $f$ valued in the unit group $\mathbb Z^\times=\{1,-1\}$; reason: the same functions
--   - encoding: a classical prover with random coins making at most $q$ adaptive evaluation queries → a probability vector on a finite set of coin outcomes, each selecting a deterministic adaptive query tree that makes at most $q$ queries on every oracle; reason: with finitely many query points, answers and outputs every randomized algorithm induces a distribution on finitely many such trees; no time bound is imposed, as in the paper
--   - reading: 'Alice's maximum-likelihood decoder is simply $D(s)=H^{\mathsf T}s$' → $H^{\mathsf T}s$ maximizes $\ell\mapsto p_f(T_X^{-1}(\ell,s))$ for every $s$; reason: the maximizer is not unique when $\hat g(s)=0$; any maximizer is a maximum-likelihood decoder
--   - reading: 'O(kn) time' → at most $k\cdot n$ XOR instructions of a linear program; reason: an explicit operation count with constant $1$
--   - reading: $O(\cdot)$ / $O_k(\cdot)$ (Section 2: implicit constants may depend on $k$ only) → $\exists C$ chosen after $k$ and before $m$, $M$, $\tau$, $q$, $T_X$ and the prover; reason: the paper's convention for the subscript $k$
--   - encoding: a batch of $M$ samples → a batch of $M\ge 1$ samples; reason: MeanTest's empirical means and PeakVerification's fraction are undefined for an empty batch
--   - generalization: Alice's private $T_X$ (Bob does not know it) → the bound holds for every fixed invertible $T_X$, and the prover is quantified after $T_X$, so it may depend on it; reason: a prover that ignores $T_X$ is one instance
--   - reading: $M=Cn^2\log n$ with a sufficiently large constant $C$ → $\exists C_0\ \forall C\ge C_0$, $M=\lceil C n^2\ln n\rceil$; reason: 'sufficiently large'; the ceiling makes $M$ an integer and the base of the logarithm only rescales $C$
--   - reading: honest Bob passes with probability $1-o(1)$ (as $n\to\infty$, $k$ fixed) → for every $\varepsilon>0$ there is $m_0$ such that for all $m\ge m_0$ and every private choice the acceptance probability is at least $1-\varepsilon$; reason: the definition of $o(1)$, uniform over the private choice as the proof's bounds are
--   - encoding: the standard oracle $O_f$ with the answer qubit in $|-\rangle$, followed by an $X$-basis measurement → the phase oracle $U_f|v\rangle=f(v)|v\rangle$, and a Hadamard layer followed by a computational-basis measurement; reason: the paper states that $O_f$ with the answer qubit in $|-\rangle$ implements $U_f$ (p. 29); the measurement statistics are identical
--   - reading: classical Bob needs $\Omega(2^{n/2})$ queries to pass with constant probability → for every $p_0>0$ there are $c>0$ and $m_0$ such that for $m\ge m_0$, $\tau=1/n$, every batch size, private choice and $q$-query prover, $\Pr[\text{accept}]\ge p_0$ implies $q\ge c\,2^{n/2}$; reason: the definition of $\Omega$ for a fixed success probability
--   - generalization: the classical lower bound at $M=Cn^2\log n$ → the classical lower bound for every batch size $M\ge1$; reason: the soundness bound behind it is uniform in $M$; $M=\lceil Cn^2\ln n\rceil$ is one instance
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 6.3, p. 32 (PDF 32), Eq. (69)-(71); Appendix D.3, pp. 45-47, Eq. (115)-(121)

import Mathlib
import Definitions.hex_60.hex_33.Def_HiddenCodeSampling_StructuredOracles

namespace HiddenCodeSampling

/-- **Eq. (70)–(71) (Section 6.3, an oracle model with an efficient decoder)**
(arXiv:2510.05262v2, p. 32; proof in Appendix D.3). Fix `k ≥ 1`; `n = k + m`, `N = 2ⁿ`.

1. Fourier sampling from `f(v) = g(u + Hb)` produces only outcomes with `T_X x = (ℓ, s)`,
   `ℓ = H^T s`;
2. hence `D(s) = H^T s` is a maximum-likelihood decoder (70);
3. `D` is computed by at most `k n` XOR operations;
4. (71) there is `C` such that for every `m ≥ 1`, `M ≥ 1`, `τ`, every `T_X` (which the prover may
   know) and every randomized classical prover making at most `q` adaptive queries,
   `Pr_{H, g, coins}[accept] ≤ C (1/n + τ² + q²/2ⁿ)`;
5. there is `C₀` such that for every `C ≥ C₀`, with `τ = 1/n` and `M = ⌈C n² log n⌉`, honest Bob
   passes with probability `1 − o(1)` uniformly in `T_X`;
6. passing with probability at least `p₀ > 0` at `τ = 1/n` forces `q ≥ c 2^{n/2}` for large `n`. -/
theorem eq_71 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
        (g : (Fin m → ZMod 2) → ℤˣ) (x : RawVec k m),
        fourierProb (structOracle T H g) x ≠ 0 → labelOf T x = linDecoder H (syndOf T x)) ∧
    (∀ (m : ℕ) (T : GL (Fin (k + m)) (ZMod 2)) (H : Matrix (Fin m) (Fin k) (ZMod 2))
        (g : (Fin m → ZMod 2) → ℤˣ), IsMLDecoder T (structOracle T H g) (linDecoder H)) ∧
    (∀ (m : ℕ) (H : Matrix (Fin m) (Fin k) (ZMod 2)), LinComputable (linDecoder H) (k * (k + m))) ∧
    (∃ C : ℝ, ∀ m M : ℕ, 1 ≤ m → 1 ≤ M → ∀ (τ : ℝ) (T : GL (Fin (k + m)) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        classicalAcceptProbHS τ T P ≤
          C * (1 / ((k + m : ℕ) : ℝ) + τ ^ 2 + (q : ℝ) ^ 2 / (2 : ℝ) ^ (k + m))) ∧
    (∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ T : GL (Fin (k + m)) (ZMod 2),
        1 - ε ≤ honestAcceptProbHS (sampleSize C (k + m)) (1 / ((k + m : ℕ) : ℝ)) T) ∧
    (∀ p₀ : ℝ, 0 < p₀ → ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : ℕ, 1 ≤ M →
      ∀ (T : GL (Fin (k + m)) (ZMod 2)),
      ∀ (q : ℕ) (Ω : Type) [Fintype Ω] (P : ClassicalProver Ω k m M), P.QueryBounded q →
        p₀ ≤ classicalAcceptProbHS (1 / ((k + m : ℕ) : ℝ)) T P →
        c * Real.sqrt ((2 : ℝ) ^ (k + m)) ≤ (q : ℝ)) := by sorry

end HiddenCodeSampling
