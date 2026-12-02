-- Prove2me | Theorems.hex_19.hex_7a.Thm_BOLDSelect_Balance_tilted_sampleMean_concentration
-- name    : BOLDSelect.Balance.tilted_sampleMean_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:59:22.863451+00:00
-- url     : https://prove2.me/theorems/197ac603-f9bd-5e9a-8c4e-cc7221ce4426
-- title:
--   Tilted sample mean: $F_l^{\otimes m}(|\bar y_m-\Psi'(l)|\ge\delta)\le\Psi''(l)/(m\delta^2)$
-- statement:
--   **Concentration of the sample mean under the exponentially tilted law (the second step of the large-deviations lower bound).**
--
--   Let $F$ be a probability distribution on $\mathbb R$ with cumulant generating function $\Psi(\lambda)=\log\int e^{\lambda w}\,F(dw)$, and let $l$ be an interior point of the set of $\lambda$ where $\int e^{\lambda w}F(dw)<\infty$. Let
--   $$F_l(dw)=\frac{e^{lw}}{\int e^{lv}F(dv)}\,F(dw)$$
--   be the exponentially tilted law. For $m\ge1$ i.i.d. samples $y_1,\dots,y_m\sim F_l$ and every $\delta>0$,
--   $$F_l^{\otimes m}\Big(\Big|\frac1m\sum_{i=1}^m y_i-\Psi'(l)\Big|\ge\delta\Big)\le\frac{\Psi''(l)}{m\,\delta^2}.$$
--
--   The tilted law has mean $\Psi'(l)$ and variance $\Psi''(l)$, so this is Chebyshev's inequality for the sample mean under $F_l$. In the Gärtner–Ellis (Cramér) argument that the paper uses on p. 3370 to derive the pairwise rate (4), it is combined with the change of measure `iid_tilt_change_of_measure`. The tilted sample mean falls in a $\delta$-window around $\Psi'(l)$ with probability tending to one, and the density $c^me^{-l\sum_iy_i}$ is at least $e^{-m(l\Psi'(l)+|l|\delta-\Psi(l))}$ on that window. Together these give the lower bound matching the Chernoff upper bound.
--
--   **Formalization Note.** $\Psi$ is Mathlib's `cgf id F`, $\Psi'(l)$ is `deriv (cgf id F) l`, $\Psi''(l)$ is `iteratedDeriv 2 (cgf id F) l`, and $F_l$ is `F.tilted (fun w => l * w)`. The hypothesis that $l$ is interior is `l ∈ interior (integrableExpSet id F)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: concentration of the sample mean under the tilted law; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem)

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem tilted_sampleMean_concentration (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m => F.tilted (fun w => l * w))
        {y | δ ≤ |(∑ i, y i) / m - deriv (cgf id F) l|} ≤
      ENNReal.ofReal (iteratedDeriv 2 (cgf id F) l / (m * δ ^ 2)) := by sorry

end BOLDSelect.Balance
