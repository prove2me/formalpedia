-- Prove2me | Theorems.hex_0e.hex_7d.Thm_DRF_MD_lexp_eq
-- name    : DRF.MD.lexp_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:55:26.550136+00:00
-- url     : https://prove2.me/theorems/0e7d62d2-63fd-5512-a462-46399818f3c8
-- title:
--   Exponential martingale identity: $E[1_G e^{c\Delta M-\frac{c^2}{2}\Delta A}]= Q(G)$
-- statement:
--   Let $M$ be a continuous $(\mathcal F_t,Q)$-martingale on $[0,T]$, $Q$ a probability measure, and $a$ a progressively measurable rate with $0\le a_t\le S$ such that $M_t^2-A_t$ is a martingale, where $A_t=\int_0^t a_u\,du$ (the structure `DRF.MD`). Let $s\le t$ in $[0,T]$, $c\in\mathbb R$ and $G\in\mathcal F_s$. Then
--
--   $$\mathbb E^Q\Big[\mathbf 1_G\,\exp\Big(c\,(M_t-M_s)-\frac{c^2}{2}(A_t-A_s)\Big)\Big]= Q(G).$$
--
--   Equivalently, $\big(e^{cM_t-\frac{c^2}{2}A_t}\big)_{t\in[0,T]}$ is a true martingale. This is the exponential-martingale identity behind the verification argument of Proposition A.3 (i) of Aïd–Possamaï–Touzi: the producer's auxiliary value $\bar V$ is computed by writing the exponential criterion as an exponential martingale times a deterministic factor.
--
--   **Formalization Note** The expectation is a lower Lebesgue integral of a nonnegative function; only the two martingale properties of the martingale problem are assumed.
-- source:
--   Aïd, Possamaï, Touzi, arXiv:1810.09063v3, proof of Proposition A.3 (i), p. 27 ("standard stochastic control theory"); exponential martingale for continuous martingales, cf. Revuz–Yor, Continuous Martingales and Brownian Motion, Ch. IV Prop. 3.4 / Karatzas–Shreve Prop. 3.3.?

import Mathlib
import Definitions.hex_8a.hex_aa.Def_DRF_MartingaleData

open MeasureTheory

theorem DRF.MD.lexp_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {T : ℝ}
    {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    (D : DRF.MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (c : ℝ) (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c * (D.M t ω - D.M s ω) -
      c ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q = Q G := by sorry
