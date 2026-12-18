-- Prove2me | Theorems.hex_27.hex_3d.Thm_ProperEqExtensive_PPADRed_intpoly_sign_const
-- name    : ProperEqExtensive.PPADRed.intpoly_sign_const
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:02:21.013763+00:00
-- url     : https://prove2.me/theorems/273d8878-af8f-5f5c-baea-4b259418a70c
-- title:
--   Integer polynomials have constant sign on $(0,1/(H+1))$
-- statement:
--   Let $p \in \mathbb{Z}[X]$ be a nonzero polynomial with integer coefficients, all of absolute value at most $H$. Then $p$ has constant sign on the interval $(0, 1/(H+1))$: for all real $s,t$ with $0<s$, $s(H+1)<1$, $0<t$, $t(H+1)<1$,
--
--   $$p(s) > 0 \iff p(t) > 0 .$$
--
--   Together with the fact that $p$ does not vanish there, this means that the sign of a parametric determinant with bounded integer coefficients at one tiny parameter value $\hat\varepsilon$ determines its sign for every $\varepsilon \in (0,\hat\varepsilon]$.
--
--   **Formalization Note** The polynomial is mapped to $\mathbb{R}[X]$ by the integer cast before evaluation.
-- source:
--   Standard root bound for integer polynomials (cf. Cauchy's bound). Used for arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 PPAD membership via Lemma 5.5 (LCP/LP basis stable for all sufficiently small epsilon).

import Mathlib

namespace ProperEqExtensive.PPADRed

theorem intpoly_sign_const (p : Polynomial ℤ) (hp : p ≠ 0) (H : ℕ) (hH : ∀ i, |p.coeff i| ≤ H) (s t : ℝ) (hs0 : 0 < s) (hs : s * (H + 1) < 1) (ht0 : 0 < t) (ht : t * (H + 1) < 1) : (0 < (p.map (Int.castRingHom ℝ)).eval s ↔ 0 < (p.map (Int.castRingHom ℝ)).eval t) := by sorry

end ProperEqExtensive.PPADRed
