-- Prove2me | Theorems.hex_12.hex_af.Thm_AHU_Arith_lemma_8_6
-- name    : AHU.Arith.lemma_8_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:44.868636+00:00
-- url     : https://prove2.me/theorems/12afb4b3-2ff2-5721-82e9-4b9c18bc56df
-- title:
--   Lemma 8.6 — the quotient of f by g depends only on the leading terms when k ≤ 2DEG(g) − DEG(f)
-- statement:
--   Over a field, let $f=f_1x^k+f_2$ with $\mathrm{DEG}(f_2)<k$ (8.25) and $g=g_1x^k+g_2$ with $\mathrm{DEG}(g_2)<k$ (8.26). Let $q=\lfloor f/g\rfloor$, $q_1=\lfloor f_1/g_1\rfloor$, $r=f-qg$, $r_1=f_1-q_1g_1$. If $\mathrm{DEG}(f)>\mathrm{DEG}(g)$ and $k\le2\mathrm{DEG}(g)-\mathrm{DEG}(f)$, then (a) $q=q_1$ and (b) $r$ and $r_1x^k$ agree in all terms of degree $k+\mathrm{DEG}(f)-\mathrm{DEG}(g)$ or higher.
--
--   Differences from the source:
--   - encoding: k ≤ 2DEG(g) − DEG(f) → (k : WithBot ℕ) + DEG(f) ≤ DEG(g) + DEG(g); reason: DEG(0) = −∞; the same inequality, without subtraction; like the book's it forces g ≠ 0
--   - encoding: r and r_1 x^k agree in all terms of degree ≥ k + DEG(f) − DEG(g) → coeff j of f − (f/g)g equals coeff j of (f_1 − (f_1/g_1)g_1)·X^k for every j ≥ k + natDegree f − natDegree g; reason: f and g are nonzero under the hypotheses, so natDegree = DEG
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.6, p. 305

import Mathlib

open Polynomial

namespace AHU.Arith

/-- Lemma 8.6 (p. 305), Aho, Hopcroft & Ullman (1974): over a field, let
`f = f₁ x^k + f₂` with `DEG(f₂) < k` (8.25) and `g = g₁ x^k + g₂` with `DEG(g₂) < k` (8.26); let
`q = ⌊f/g⌋`, `q₁ = ⌊f₁/g₁⌋`, `r = f − q g`, `r₁ = f₁ − q₁ g₁`.  If `DEG(f) > DEG(g)` and
`k ≤ 2 DEG(g) − DEG(f)`, then
a) `q = q₁`, and
b) `r` and `r₁ x^k` agree in all terms of degree `k + DEG(f) − DEG(g)` or higher. -/
theorem lemma_8_6 {K : Type*} [Field K] (f f₁ f₂ g g₁ g₂ : K[X]) (k : ℕ)
    (hf : f = f₁ * X ^ k + f₂) (hf₂ : f₂.degree < k)
    (hg : g = g₁ * X ^ k + g₂) (hg₂ : g₂.degree < k)
    (hfg : g.degree < f.degree) (hk : (k : WithBot ℕ) + f.degree ≤ g.degree + g.degree) :
    f / g = f₁ / g₁ ∧
      ∀ j : ℕ, k + (f.natDegree - g.natDegree) ≤ j →
        (f - (f / g) * g).coeff j = ((f₁ - (f₁ / g₁) * g₁) * X ^ k).coeff j := by sorry

end AHU.Arith
