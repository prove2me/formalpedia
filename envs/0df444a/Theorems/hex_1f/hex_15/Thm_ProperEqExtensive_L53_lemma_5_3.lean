-- Prove2me | Theorems.hex_1f.hex_15.Thm_ProperEqExtensive_L53_lemma_5_3
-- name    : ProperEqExtensive.L53.lemma_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:27:48.797157+00:00
-- url     : https://prove2.me/theorems/1f152de7-12ff-583a-892a-9c489592af95
-- title:
--   Lemma 5.3 (Farina–Gatti): complementary bases of a parametric LCP are stable below an explicit $\varepsilon^\ast$
-- statement:
--   This is the basis-stability lemma for parametric linear complementarity problems (LCPs) of Farina and Gatti, used in the paper as Lemma 5.3, with an explicit threshold.
--
--   Let $M(\varepsilon)\in\mathbb Z[\varepsilon]^{m\times m}$ and $q(\varepsilon)\in\mathbb Z[\varepsilon]^m$ have entries of degree at most $d$ and integer coefficients of absolute value at most $h\ge1$. Consider the LCP
--   $$P(\varepsilon):\qquad w=M(\varepsilon)z+q(\varepsilon),\qquad z,w\ge0,\qquad z_kw_k=0\ \ (k=1,\dots,m).$$
--   A choice $C\subseteq[m]$ of basic $z$-variables (the other indices have basic $w$-variables) gives the complementary basis matrix $B_C(\varepsilon)$. Its column $k$ is $-M(\varepsilon)_{\cdot k}$ if $k\in C$ and the unit vector $e_k$ otherwise. The basis is *feasible* at $\varepsilon$ if $\det B_C(\varepsilon)\ne0$ and $B_C(\varepsilon)^{-1}q(\varepsilon)\ge0$. Put
--   $$\varepsilon^\ast=\frac{1}{2\,\big(m!\,((d+1)h)^m+1\big)}.$$
--   Then $\varepsilon^\ast>0$, and its bit size is polynomial in $m$, $d$ and the bit size of $h$. Moreover, if $C$ is a feasible complementary basis for $P(\varepsilon^\ast)$, then for every $0<\varepsilon\le\varepsilon^\ast$:
--
--   1. $C$ is a feasible complementary basis for $P(\varepsilon)$;
--   2. it yields a solution of $P(\varepsilon)$: there are $z,w\ge0$ with $z_k=0$ for $k\notin C$, $w_k=0$ for $k\in C$, and $w=M(\varepsilon)z+q(\varepsilon)$.
--
--   Hence a basis that is feasible at the explicit, singly-exponentially small parameter $\varepsilon^\ast$ stays feasible on the whole interval $(0,\varepsilon^\ast]$. This is what allows the paper to solve the perturbed LCP at a single small $\hat\varepsilon$ and read off a limit solution (the PPAD part of Theorem 5.7).
--
--   **Formalization Note** The basis matrix and the right-hand side are passed as functions `B ε` and `y ε`, characterized entrywise by hypotheses `hB` and `hy`. Polynomials are evaluated at a real $\varepsilon$ through `Int.castRingHom ℝ`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, p. 14 (PDF p. 16), Lemma 5.3 (Farina and Gatti, 2017): 'There exists some ε*>0, expressible in a number of bits polynomial in d and the representation size of P, such that every complementary basis for P(ε*) remains a complementary basis for P(ε) for all 0<ε≤ε*.'

import Mathlib

open Polynomial Matrix

namespace ProperEqExtensive.L53

theorem lemma_5_3 (m d h : ℕ) (M : Matrix (Fin m) (Fin m) ℤ[X]) (q : Fin m → ℤ[X])
    (hMd : ∀ r k, (M r k).natDegree ≤ d) (hqd : ∀ r, (q r).natDegree ≤ d)
    (hMh : ∀ r k n, |(M r k).coeff n| ≤ h) (hqh : ∀ r n, |(q r).coeff n| ≤ h) (h1 : 1 ≤ h)
    (C : Fin m → Bool) (B : ℝ → Matrix (Fin m) (Fin m) ℝ) (y : ℝ → Fin m → ℝ)
    (hB : ∀ ε r k, B ε r k =
      if C k then -((M r k).map (Int.castRingHom ℝ)).eval ε else if r = k then 1 else 0)
    (hy : ∀ ε r, y ε r = ((q r).map (Int.castRingHom ℝ)).eval ε) :
    let εs : ℝ := 1 / (2 * (((m.factorial * ((d + 1) * h) ^ m : ℕ) : ℝ) + 1))
    0 < εs ∧
    (((B εs).det ≠ 0 ∧ ∀ k, 0 ≤ ((B εs)⁻¹ *ᵥ y εs) k) →
      ∀ ε : ℝ, 0 < ε → ε ≤ εs →
        ((B ε).det ≠ 0 ∧ ∀ k, 0 ≤ ((B ε)⁻¹ *ᵥ y ε) k) ∧
        ∃ z w : Fin m → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, C k = false → z k = 0) ∧
          (∀ k, C k = true → w k = 0) ∧
          ∀ r, w r = ∑ k, ((M r k).map (Int.castRingHom ℝ)).eval ε * z k + y ε r) := by sorry

end ProperEqExtensive.L53
