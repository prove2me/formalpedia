-- Prove2me | Theorems.hex_2f.hex_66.Thm_FoundationsML_MultiClass_dyadic_margin_levels_union_tail_bound
-- name    : FoundationsML.MultiClass.dyadic_margin_levels_union_tail_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:25:50.926527+00:00
-- url     : https://prove2.me/theorems/2f661204-8a0f-513c-8654-fdfc052cc907
-- title:
--   Levels $\varepsilon_j=n^{\gamma/2-1}4^j$ at scales $\delta_j=2^{-2j/\gamma}$ and $\sum_j e^{-n\varepsilon_j/2}\le2e^{-n^{\gamma/2}/2}$ (Koltchinskii–Panchenko (3.15))
-- statement:
--   This theorem records the deterministic computations behind the union bound (3.15) in Koltchinskii and Panchenko's proof of Theorem 5, which turns Theorem 6 into a statement uniform over all margin scales.
--
--   Let $0<\gamma<2$ and $n\ge1$. Put $\alpha'=2\gamma/(2-\gamma)$ and consider the dyadic scales and levels
--   $$
--   \delta_j=2^{-2j/\gamma},\qquad\varepsilon_j=\Big(\frac1{n\,\delta_j^{\alpha'}}\Big)^{2/(2+\alpha')},\qquad j\ge0 .
--   $$
--   Then:
--
--   1. **(closed form)** $\varepsilon_j=n^{\gamma/2-1}\,4^{\,j}$;
--   2. **(ratio)** $\varepsilon_{j+1}=4\,\varepsilon_j$;
--   3. **(exponent)** $\dfrac{n\varepsilon_j}{2}=\dfrac{n^{\gamma/2}}{2}\,4^{\,j}$;
--   4. **(summability and tail bound)** the series $\sum_{j\ge0}e^{-n\varepsilon_j/2}$ converges and
--   $$
--   \sum_{j\ge0}\exp\Big\{-\frac{n\varepsilon_j}{2}\Big\}\le2\exp\Big\{-\frac{n^{\gamma/2}}{2}\Big\}.
--   $$
--
--   In the paper, Theorem 6 is applied at each scale $\delta_j$ with level $\varepsilon_j$, giving failure probabilities of order $e^{-n\varepsilon_j/2}$. Part 4 shows that the union over all $j$ costs only a constant factor; this is the second inequality in (3.15). Part 2 is used when comparing the levels at consecutive scales $\delta_{j-1}$ and $\delta_j$ in the final step of the proof.
--
--   **Formalization Note** Real powers are `Real.rpow`, and $4^j$ is a natural-number power. The paper takes $\gamma\in(0,1]$; the computations hold for $0<\gamma<2$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Theorem 5, p. 16, display (3.15): delta_j := 2^{-2j/gamma}, eps_j := (1/(n delta_j^{alpha'}))^{2/(2+alpha')}, alpha' := 2gamma/(2-gamma); sum_{j>=0} exp{-(n^{gamma/2}/2) 2^{2j}} <= B exp{-n^{gamma/2}/2}

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem dyadic_margin_levels_union_tail_bound (γ : ℝ) (hγ0 : 0 < γ) (hγ2 : γ < 2) (n : ℕ) (hn : 0 < n)
    (δ ε : ℕ → ℝ) (hδ : ∀ j : ℕ, δ j = (2 : ℝ) ^ (-(2 * (j : ℝ) / γ)))
    (hε : ∀ j : ℕ, ε j =
      (1 / ((n : ℝ) * δ j ^ (2 * γ / (2 - γ)))) ^ (2 / (2 + 2 * γ / (2 - γ)))) :
    (∀ j : ℕ, ε j = (n : ℝ) ^ (γ / 2 - 1) * 4 ^ j) ∧
    (∀ j : ℕ, ε (j + 1) = 4 * ε j) ∧
    (∀ j : ℕ, (n : ℝ) * ε j / 2 = (n : ℝ) ^ (γ / 2) / 2 * 4 ^ j) ∧
    Summable (fun j : ℕ => Real.exp (-((n : ℝ) * ε j / 2))) ∧
    ∑' j : ℕ, Real.exp (-((n : ℝ) * ε j / 2)) ≤ 2 * Real.exp (-((n : ℝ) ^ (γ / 2) / 2)) := by sorry

end FoundationsML.MultiClass
