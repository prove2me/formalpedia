-- Prove2me | Theorems.hex_30.hex_56.Thm_FoundationsML_ModelSelection_cv_expected_oracle_one_plus_eps
-- name    : FoundationsML.ModelSelection.cv_expected_oracle_one_plus_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:26.620454+00:00
-- url     : https://prove2.me/theorems/3056c94a-225f-5445-8f9d-b8138719ab77
-- title:
--   Cross-validation oracle inequality in expectation: $\mathbb E[R(h_{\mathrm{CV}})]\le(1+\varepsilon)\mathbb E[R(h_{S_1,k})]+O\big(\frac{\log k}{\varepsilon m_2}\big)$
-- statement:
--   An in-expectation counterpart of Theorem 4.4 (cross-validation versus SRM). A penalized form of cross-validation is, in expectation over the whole sample, competitive with every fixed index $k$, up to the factor $1+\varepsilon$ and a $\log k/m_2$ penalty.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be a hypothesis depending only on $S_1$, for instance the ERM solution over $H_k$. Assume it has a measurable disagreement set, and that $S_1\mapsto R(h_{S_1,k})$ is measurable for every $k$. Fix $\varepsilon>0$, and let $k_{\mathrm{cv}}(S_1,S_2)\ge1$ be a jointly measurable index minimizing the penalized validation error
--   $$\widehat R_{S_2}(h_{S_1,k})+\frac{1+\varepsilon}{2\varepsilon m_2}\log\frac{\pi^2k^2}{6}$$
--   over $k\ge1$; this is the selection rule (4.7) with a $\log k$ penalty. Then for every $k\ge1$,
--   $$\mathbb E_{S_1,S_2}\big[R(h_{S_1,k_{\mathrm{cv}}})\big]\le(1+\varepsilon)\,\mathbb E_{S_1}\big[R(h_{S_1,k})\big]+\frac{(1+\varepsilon)^2}{2\varepsilon m_2}\log\frac{\pi^2k^2}{6}.$$
--
--   In words: on average, the cross-validated hypothesis is nearly as good as the hypothesis trained with the best fixed index chosen in hindsight. The price is the multiplicative factor $1+\varepsilon$ and an additive term $O(\log k/(\varepsilon m_2))$, much smaller than the $O(\sqrt{\log k/m_2})$ deviation terms of Theorem 4.4.
--
--   **Formalization Note.** The expectation over $(S_1,S_2)$ is taken under $D^{m_1}\otimes D^{m_2}$. Joint measurability of $k_{\mathrm{cv}}$ and measurability of $S_1\mapsto R(h_{S_1,k})$ are assumed so that both sides are genuine expectations.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4 (cross-validation, eq. (4.7) and Theorem 4.4 with its conditioning-on-S1 proof), pp. 68-70; multiplicative exponential-moment bounds of Appendix D, Jensen's inequality, and Fubini

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Expected oracle inequality for penalized cross-validation over a training/validation split
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
eq. (4.7) and Theorem 4.4, pp. 68-70): if `kcv` minimizes the validation error penalized by
`(1+ε) log(π² k²/6)/(2ε m₂)`, then for every `k ≥ 1`,
`E[R(h_{S₁,kcv})] ≤ (1+ε) E[R(h_{S₁,k})] + (1+ε)² log(π² k²/6)/(2ε m₂)`. -/
theorem cv_expected_oracle_one_plus_eps {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (hR_meas : ∀ k, Measurable (fun S1 => GeneralizationError D c (g S1 k)))
    (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkcv_meas : Measurable (fun p : (Fin m1 → X) × (Fin m2 → X) => kcv p.1 p.2))
    (hk1 : ∀ S1 S2, 1 ≤ kcv S1 S2) (ε : ℝ) (hε : 0 < ε)
    (hopt : ∀ S1 S2 k, 1 ≤ k →
      EmpiricalError S2 c (g S1 (kcv S1 S2)) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (kcv S1 S2 : ℝ) ^ 2 / 6) / (2 * ε * m2) ≤
        EmpiricalError S2 c (g S1 k) +
          (1 + ε) * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2))
    (k : ℕ) (hk : 1 ≤ k) :
    ∫ p, GeneralizationError D c (g p.1 (kcv p.1 p.2))
        ∂(Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))) ≤
      (1 + ε) * ∫ S1, GeneralizationError D c (g S1 k) ∂(Measure.pi (fun _ : Fin m1 => D)) +
        (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * (k : ℝ) ^ 2 / 6) / (2 * ε * m2) := by sorry

end FoundationsML.ModelSelection
