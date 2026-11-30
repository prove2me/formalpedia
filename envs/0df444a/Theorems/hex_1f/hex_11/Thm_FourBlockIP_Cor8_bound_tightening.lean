-- Prove2me | Theorems.hex_1f.hex_11.Thm_FourBlockIP_Cor8_bound_tightening
-- name    : FourBlockIP.Cor8.bound_tightening
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:01.464106+00:00
-- url     : https://prove2.me/theorems/1f11e4d8-2633-47ab-99cd-89d6194d8bf1
-- title:
--   Tightening the bounds around the LP optimum keeps the proximal optimum and gives width $\le 2B$ (Koutecký–Lassota–Ligthart, proof of Corollary 8)
-- statement:
--   Let $l,u,x\in\mathbb Z^N$ with $l\le x\le u$, let $y^*\in\mathbb R^N$ and $B\ge0$ with $\|x-y^*\|_\infty\le B$ (as provided by the proximity bound for an optimal LP solution $y^*$). Define the tightened bounds
--
--   $$l'_j=\max\{l_j,\lceil y^*_j-B\rceil\},\qquad u'_j=\min\{u_j,\lfloor y^*_j+B\rfloor\}\qquad(j\in[N]).$$
--
--   Then
--
--   1. $x$ is still within the bounds: $l'\le x\le u'$;
--   2. every coordinate width satisfies $u'_j-l'_j\le2B$, so $\|u'-l'\|_\infty\le2B$ and in particular $\log\|u'-l'\|_\infty\le\log(1+2B)$.
--
--   In the proof of Corollary 8 this replaces arbitrary (possibly infinite) bounds by bounds whose width is controlled by the proximity bound $B\le(p+tn)(\sqrt{p+tn}\,\Delta)^{p+tn}$, so that Theorem 2 runs in strongly polynomial time in the remaining parameters.
--
--   **Formalization Note** The bounds $l,u$ are finite integers here; a coordinate with an infinite bound is covered by taking that bound to be any integer beyond $y^*_j\pm B$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 15, proof of Corollary 8: 'By updating the variable bounds to l′_j = max{l_j, ⌈y*_j − B⌉} and u′_j = min{u_j, ⌊y*_j + B⌋} for j ∈ [p+tn], we do not lose the optimal solution x* in (9) ... where log ∥u′ − l′∥∞ ≤ log(1+2B)'

import Mathlib

namespace FourBlockIP.Cor8

theorem bound_tightening {N : ℕ} (l u x : Fin N → ℤ) (y : Fin N → ℝ) (B : ℝ)
    (hx : ∀ j, l j ≤ x j ∧ x j ≤ u j) (hB : ∀ j, |(x j : ℝ) - y j| ≤ B) :
    (∀ j, max (l j) ⌈y j - B⌉ ≤ x j ∧ x j ≤ min (u j) ⌊y j + B⌋) ∧
    ∀ j, ((min (u j) ⌊y j + B⌋ - max (l j) ⌈y j - B⌉ : ℤ) : ℝ) ≤ 2 * B := by sorry

end FourBlockIP.Cor8
