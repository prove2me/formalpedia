-- Prove2me | Theorems.hex_0c.hex_24.Thm_FoundationsML_ModelSelection_cv_inverse_square_penalty_one_plus_eps_oracle_inequality
-- name    : FoundationsML.ModelSelection.cv_inverse_square_penalty_one_plus_eps_oracle_inequality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:30.947868+00:00
-- url     : https://prove2.me/theorems/0c2492b1-d91a-5469-a419-512972e9792b
-- title:
--   Penalized cross-validation: $R(h_{\mathrm{CV}})\le(1+\varepsilon)^2R(h_{S_1,k})+O(\log(k^2/\delta)/(\varepsilon m_2))$ w.p. $1-\delta$
-- statement:
--   A fast-rate, high-probability guarantee for cross-validation over a countable parameter grid with a complexity penalty.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and each parameter $k\ge1$, let $h_{S_1,k}$ be a hypothesis trained on $S_1$ with measurable disagreement set. Fix $0<\varepsilon\le1$, and let $k_{\mathrm{cv}}(S_1,S_2)\ge1$ minimize the penalized validation error
--   $$\widehat R_{S_2}(h_{S_1,k})+\frac{(1+\varepsilon)\log(\pi^2k^2/6)}{2\varepsilon m_2}$$
--   over $k\ge1$, in the spirit of the SRM rule (4.4) applied to the validation criterion (4.7). Then for every $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)\sim D^{m_1}\otimes D^{m_2}$, simultaneously for every $k\ge1$,
--   $$R\big(h_{S_1,k_{\mathrm{cv}}}\big)\le(1+\varepsilon)^2R\big(h_{S_1,k}\big)+\frac{(1+\varepsilon)(3+\varepsilon)\log\big(\pi^2k^2/(3\delta)\big)}{2\varepsilon\,m_2}.$$
--
--   The penalty lets cross-validation range over infinitely many parameter values. The price of competing with the $k$-th one is only $O(\log k/m_2)$, and the selection rule does not depend on $\delta$.
--
--   **Formalization Note.** The probability is the measure of the event under $D^{m_1}\otimes D^{m_2}$, converted to a real number. No measurability of $k_{\mathrm{cv}}$ or of the event is assumed; the lower bound holds for the product measure (an outer measure on non-measurable sets).
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3 (SRM rule eq. (4.4), Theorem 4.2 union bound with weights) and Section 4.4 (cross-validation eq. (4.7), conditioning-on-S1 argument of Theorem 4.4), pp. 64-71; multiplicative Chernoff-type bounds of Appendix D

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- High-probability `(1+ε)` oracle inequality for penalized cross-validation over a countable
parameter grid with the inverse-square penalty (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Sections 4.3-4.4, eqs. (4.4), (4.7), Theorem 4.4, pp. 64-71):
with probability at least `1 - δ` over `(S₁, S₂)`, simultaneously for every `k ≥ 1`,
`R(h_{S₁,kcv}) ≤ (1+ε)² R(h_{S₁,k}) + (1+ε)(3+ε) log(π² k² / (3δ)) / (2ε m₂)`. -/
theorem cv_inverse_square_penalty_one_plus_eps_oracle_inequality {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ) (hk1 : ∀ S1 S2, 1 ≤ kcv S1 S2)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hopt : ∀ S1 S2 k, 1 ≤ k →
      EmpiricalError S2 c (g S1 (kcv S1 S2)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (kcv S1 S2 : ℝ) ^ 2 / 6) / (2 * ε * m2) ≤
        EmpiricalError S2 c (g S1 k) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2))
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) | ∀ k : ℕ, 1 ≤ k →
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            (1 + ε) ^ 2 * GeneralizationError D c (g p.1 k) +
              (1 + ε) * (3 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / (3 * δ)) / (2 * ε * m2)}).toReal := by sorry

end FoundationsML.ModelSelection
