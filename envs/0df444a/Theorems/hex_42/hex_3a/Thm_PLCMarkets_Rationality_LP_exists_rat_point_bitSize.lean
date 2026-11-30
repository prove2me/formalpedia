-- Prove2me | Theorems.hex_42.hex_3a.Thm_PLCMarkets_Rationality_LP_exists_rat_point_bitSize
-- name    : PLCMarkets.Rationality.LP.exists_rat_point_bitSize
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:37.121744+00:00
-- url     : https://prove2.me/theorems/423a1705-5c6c-511a-a939-e91dc5d6800e
-- title:
--   Rational solutions of polynomial bit size for rational linear systems
-- statement:
--   **Rational points of rational polyhedra with polynomially many bits.**
--
--   Let $\iota$ be a finite set of $N$ variables. Consider a finite system of non-strict rational linear inequalities $a_r\cdot z\le b_r$ ($r\in\kappa$) and of strict ones $a'_s\cdot z< b'_s$ ($s\in\sigma$), all with rational coefficients. Assume there are integers $D\ge1$ and $H\ge D$ such that multiplying any coefficient or right-hand side by $D$ gives an integer of absolute value at most $H$.
--
--   If the system has a real solution $z_0\in\mathbb R^\iota$ with $z_0\ge0$, then it has a rational solution $z\in\mathbb Q^\iota$ with $z\ge0$ all of whose coordinates are small: for every $m\in\iota$,
--   $$\operatorname{bits}(z_m)\;\le\;2\Big((N+1)^2+(N+1)\,\operatorname{size}(H)+1\Big),$$
--   where $\operatorname{bits}(a/b)$ is the binary length of $|a|$ plus that of $b$ for $a/b$ in lowest terms, and $\operatorname{size}(H)$ is the binary length of $H$.
--
--   The bound depends only on the number of variables and on the height $H$ of the scaled data, not on the number of constraints. This is the quantitative fact about vertices of rational linear programs that the proof of Theorem 4.1 of Vazirani–Yannakakis relies on ("the LP has a rational optimal solution of polynomial bit size"): a feasible region with a nonnegativity constraint is pointed, so it has a vertex, which is the unique solution of a square nonsingular subsystem and is therefore given by Cramer's rule with determinants bounded by $N!\,H^N$. Strict inequalities are handled by one extra variable.
-- source:
--   Vazirani–Yannakakis, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, proof of Theorem 4.1 (p. 10:9): 'the LP has a rational optimal solution of polynomial bit size'; standard vertex/Cramer bound, e.g. Schrijver, Theory of Linear and Integer Programming (1986), Cor. 3.2b and §10.1

import Mathlib
import Definitions.hex_06.hex_c9.Def_PLCMarkets_Rationality_EncodingSize

theorem PLCMarkets.Rationality.LP.exists_rat_point_bitSize
    {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype σ]
    (A : κ → ι → ℚ) (b : κ → ℚ) (A' : σ → ι → ℚ) (b' : σ → ℚ) (D H : ℕ)
    (hD : 0 < D) (hDH : D ≤ H)
    (hA : ∀ r m, ∃ k : ℤ, (D : ℚ) * A r m = k ∧ |k| ≤ H)
    (hb : ∀ r, ∃ k : ℤ, (D : ℚ) * b r = k ∧ |k| ≤ H)
    (hA' : ∀ s m, ∃ k : ℤ, (D : ℚ) * A' s m = k ∧ |k| ≤ H)
    (hb' : ∀ s, ∃ k : ℤ, (D : ℚ) * b' s = k ∧ |k| ≤ H)
    (z₀ : ι → ℝ) (h₀ : ∀ m, 0 ≤ z₀ m)
    (h₁ : ∀ r, ∑ m, (A r m : ℝ) * z₀ m ≤ b r)
    (h₂ : ∀ s, ∑ m, (A' s m : ℝ) * z₀ m < b' s) :
    ∃ z : ι → ℚ, (∀ m, 0 ≤ z m) ∧ (∀ r, ∑ m, A r m * z m ≤ b r) ∧
      (∀ s, ∑ m, A' s m * z m < b' s) ∧
      ∀ m, PLCMarkets.Rationality.bitSize (z m) ≤
        2 * ((Fintype.card ι + 1) ^ 2 + (Fintype.card ι + 1) * Nat.size H + 1) := by sorry
