-- Prove2me | Theorems.hex_1d.hex_55.Thm_TalComposition_theorem_1
-- name    : TalComposition.theorem_1
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:56:59.109478+00:00
-- url     : https://prove2.me/theorems/1d558686-b87b-52b9-8fa3-a33ee944eba7
-- title:
--   Tal's Theorem 1: low real degree does not force a large parity restriction
-- statement:
--   For every $\varepsilon>0$ and $\delta>0$ there are infinitely many $N$ with a Boolean function $f:\{0,1\}^N\to\{0,1\}$ satisfying two conditions. First, $\deg_{\mathbb R}(f)\le\varepsilon N$. Second, $\mathrm{mr}(f)\ge(1-\delta)N$: no restriction fixing fewer than $(1-\delta)N$ variables turns $f$ into a parity function (an affine function over $\mathbb F_2$, constants included).
--
--   Tal builds the example from $\mathrm{WHIP}_n(x)=\mathrm{IP}_n(\mathrm{WH}\cdot x)$ on $2^{2n}$ variables. Its degree is $2^{2n-1}$ and its minimal restriction size is at least $2^{2n}-2^n$. Composition multiplies degrees and at least multiplies minimal restriction sizes. The power $(\mathrm{WHIP}_n)^m$ therefore has degree $2^{-m}N$ and minimal restriction size at least $(1-2^{-n})^mN$.
--
--   **Conventions.** Booleans are encoded as $\mathrm{true}\mapsto-1$, $\mathrm{false}\mapsto+1$. "Degree at most $d$ over the reals" is stated as: every unnormalised Fourier coefficient $\sum_x\chi_S(x)(-1)^{f(x)}$ with $|S|>d$ vanishes, where $\chi_S(x)=\prod_{i\in S}(-1)^{x_i}$. For $|S|\ge1$ this is the same as the vanishing of the coefficients of $f$ as a $\{0,1\}$-valued polynomial, so it is the real degree. "$f$ becomes a parity function under the restriction $x|_F=a|_F$" is stated as: there exist $w$ and $c$ with $f(x)=c\oplus\bigoplus_{i\in w}x_i$ for every $x$ agreeing with $a$ on $F$. Constants count as parities ($w=\emptyset$), as in Definition 2.4 of the source. "Infinitely many $N$" is stated as: for every $N_0$ there is such an $N\ge N_0$.
-- source:
--   A. Tal, "Properties and Applications of Boolean Function Composition", Proceedings of the 4th Innovations in Theoretical Computer Science Conference (ITCS 2013), pp. 441-454 (preprint ECCC TR12-163 / arXiv:1211.4473). Question 1.1 (A. Kalai's question from Mossel-O'Donnell-Servedio, "Learning functions of k relevant variables", JCSS 2004), Definition 2.4 (minimal restriction size mr: f is a parity function / affine over F2 if f(x) = c + sum_{i in S} x_i mod 2), Example 4.1 (WHIP_n), Theorem 4.2, Lemma 3.1 (Properties 1 and 8), and Theorem 1 (restated in Section 4.2): "For any eps > 0 and delta > 0 there exist infinitely many integers N and Boolean functions f : {0,1}^N -> {0,1} such that deg(f) <= eps*N and mr(f) >= (1-delta)*N. In particular, for eps = delta < 1/3 this answers A. Kalai's question."

import Mathlib

theorem TalComposition.theorem_1 (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (N₀ : ℕ) :
    ∃ N : ℕ, N₀ ≤ N ∧ ∃ f : (Fin N → Bool) → Bool,
      (∀ S : Finset (Fin N), ε * N < S.card →
        ∑ x : Fin N → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if f x then -1 else 1) = 0) ∧
      (∀ (F : Finset (Fin N)) (a : Fin N → Bool), (F.card : ℝ) < (1 - δ) * N →
        ¬ ∃ (w : Finset (Fin N)) (c : Bool), ∀ x : Fin N → Bool, (∀ i ∈ F, x i = a i) →
          f x = xor c (decide (Odd (w.filter (fun i => x i = true)).card))) := by sorry
