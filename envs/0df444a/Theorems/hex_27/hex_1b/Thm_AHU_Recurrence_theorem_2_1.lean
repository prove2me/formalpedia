-- Prove2me | Theorems.hex_27.hex_1b.Thm_AHU_Recurrence_theorem_2_1
-- name    : AHU.Recurrence.theorem_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:16.331176+00:00
-- url     : https://prove2.me/theorems/271b3bee-d39e-5995-9a76-5810dfedf934
-- title:
--   Theorem 2.1 — $T(n)=aT(n/c)+bn$, $T(1)=b$ on powers of $c$: $O(n)$ if $a<c$, $O(n\log n)$ if $a=c$, $O(n^{\log_c a})$ if $a>c$
-- statement:
--   Let $a,b,c$ be nonnegative real constants with $c>1$, and let $T$ be a real function satisfying the recurrence
--   $$T(n)=\begin{cases} b, & n=1,\\ aT(n/c)+bn, & n>1,\end{cases}$$
--   for $n$ a power of $c$. Then, along the powers $n=c^k$ of $c$,
--   $$T(n)=\begin{cases} O(n), & a<c,\\ O(n\log n), & a=c,\\ O(n^{\log_c a}), & a>c,\end{cases}$$
--   where $\log$ is the base-2 logarithm and $\log_c$ the base-$c$ logarithm. Here "$g(n)$ is $O(f(n))$" has the book's meaning (§1.1, p. 2): there is a constant $C$ with $g(n)\le C f(n)$ for all but finitely many $n$; along the powers of $c$ this says $T(c^k)\le C f(c^k)$ for all sufficiently large $k$. All three cases are stated, as three implications in one theorem.
--
--   Differences from the source:
--   - reading: $c$ a nonnegative constant, $n$ ranging over the powers of $c$ → $c>1$; reason: the recurrence's case $n>1$ for $n$ a power of $c$ and the subproblem size $n/c$ presuppose $c>1$; for $c\in\{0,1\}$ the powers of $c$ form a finite set (the subproblem size $n/c$ is undefined or not smaller) and the statement is empty; for $0<c<1$ no power of $c$ exceeds $1$, so the recurrence determines $T$ only at $n=1$ and the $O$-bounds fail (take $T(c^k)=k\,c^{-k}$ for $k\ge1$). Source context (p. 65: "divide problems of any size as nearly into $c$ equal parts as possible", "the smallest power of $c$ equal to or greater than $n$") fixes $c>1$.
--   - encoding: $T$ defined on the powers of $c$ → `T : ℝ → ℝ` with hypotheses `T 1 = b` and `T (c^(k+1)) = a * T (c^(k+1) / c) + b * c^(k+1)` for all `k : ℕ`; reason: the powers $c^k$, $k\ge1$, are exactly the powers of $c$ greater than $1$ when $c>1$; values off the powers of $c$ do not appear; same instances.
--   - encoding: "$T(n)=O(f(n))$ for $n$ a power of $c$" → `∃ C : ℝ, ∀ᶠ k : ℕ in atTop, T (c^k) ≤ C * f (c^k)`; reason: the book's definition of $O$ (p. 2: $g(n)\le Cf(n)$ for all but a finite set of $n$) restricted to $n=c^k$, and $k\mapsto c^k$ is injective for $c>1$; same instances.
--   - encoding: $\log n$ (base 2, footnote p. 3) and $n^{\log_c a}$ → `Real.logb 2 (c^k)` and the real power `(c^k) ^ Real.logb c a`; reason: Lean's real logarithms and rpow agree with the book's at the positive arguments used; same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 2.1, p. 64

import Mathlib

open Filter

namespace AHU.Recurrence

/-- **Theorem 2.1** (Aho–Hopcroft–Ullman 1974, p. 64). Let `a, b, c` be nonnegative constants
(`c > 1`, so that `n` ranges over the powers `c^k`, `k ∈ ℕ`). The solution to the recurrence
`T(n) = b` for `n = 1`, `T(n) = a T(n/c) + b n` for `n > 1`, for `n` a power of `c`, is
`O(n)` if `a < c`, `O(n log n)` if `a = c` (`log` base 2), and `O(n^{log_c a})` if `a > c`.

`g(n)` is `O(f(n))` in the book's sense (p. 2): there is a constant `C` with `g(n) ≤ C f(n)` for
all but finitely many `n`; along `n = c^k` this is "for all sufficiently large `k`". -/
theorem theorem_2_1 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 1 < c)
    (T : ℝ → ℝ) (hT1 : T 1 = b)
    (hT : ∀ k : ℕ, T (c ^ (k + 1)) = a * T (c ^ (k + 1) / c) + b * c ^ (k + 1)) :
    (a < c → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, T (c ^ k) ≤ C * c ^ k) ∧
    (a = c → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      T (c ^ k) ≤ C * (c ^ k * Real.logb 2 (c ^ k))) ∧
    (c < a → ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      T (c ^ k) ≤ C * (c ^ k) ^ Real.logb c a) := by sorry

end AHU.Recurrence
