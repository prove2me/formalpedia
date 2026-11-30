-- Prove2me | Theorems.hex_0b.hex_94.Thm_FoundationsML_ModelSelection_cv_versus_srm_one_plus_eps_bound
-- name    : FoundationsML.ModelSelection.cv_versus_srm_one_plus_eps_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:43.956854+00:00
-- url     : https://prove2.me/theorems/0b942eb7-7ff1-5e70-916d-4ef799478291
-- title:
--   Theorem 4.4, fast rate with constant $(1+\varepsilon)^2$: $R(h_{\mathrm{CV}})\le(1+\varepsilon)^2R(h_{\mathrm{SRM}})+O\big(\frac{\log(k/\delta)}{\varepsilon m_2}\big)$
-- statement:
--   A fast-rate counterpart of Theorem 4.4 whose multiplicative constant can be made arbitrarily close to $1$. It compares the hypothesis selected by cross-validation with the one returned by SRM on the training part of the sample.
--
--   Let $D$ be a probability distribution on a measurable space $\mathcal X$ and $c$ a target labeling. The sample is split into a training sample $S_1\sim D^{m_1}$ and an independent validation sample $S_2\sim D^{m_2}$, $m_2\ge1$. For each $S_1$ and $k\ge1$, let $h_{S_1,k}$ be a hypothesis depending only on $S_1$, with measurable disagreement set. Let $k_{\mathrm{srm}}(S_1)$ be any index depending only on $S_1$, and let $k_{\mathrm{cv}}(S_1,S_2)\ge1$ satisfy
--   $$\widehat R_{S_2}\big(h_{S_1,k_{\mathrm{cv}}}\big)\le\widehat R_{S_2}\big(h_{S_1,k_{\mathrm{srm}}}\big),$$
--   as the cross-validation rule (4.7) does. Then for every $0<\varepsilon\le1$ and $\delta>0$, with probability at least $1-\delta$ over $(S_1,S_2)$,
--   $$R\big(h_{S_1,k_{\mathrm{cv}}}\big)\le(1+\varepsilon)^2R\big(h_{S_1,k_{\mathrm{srm}}}\big)+\frac{(1+\varepsilon)^2}{2\varepsilon m_2}\log\frac{\pi^2k_{\mathrm{cv}}^2}{3\delta}+\frac{1+\varepsilon}{\varepsilon m_2}\log\frac2\delta .$$
--
--   Theorem 4.4 bounds $R(h_{\mathrm{CV}})-R(h_{\mathrm{SRM}})$ by $O(\sqrt{\log(k/\delta)/m_2})$. Here the comparison is multiplicative with constant $(1+\varepsilon)^2$, and the additive terms are $O(\log(k/\delta)/(\varepsilon m_2))$. Optimizing $\varepsilon$ gives deviations of order $\sqrt{R(h_{\mathrm{SRM}})\log(k/\delta)/m_2}+\log(k/\delta)/m_2$. For $\varepsilon=1$ it gives the constant $4$; see also the factor-three version `cv_versus_srm_factor_three_bound`.
--
--   **Formalization Note.** The probability of the joint event is the outer measure under $D^{m_1}\otimes D^{m_2}$; no measurability in $S_1$ or of the selection rules is assumed.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, Theorem 4.4 and eq. (4.7) (cross-validation vs. SRM) and the proof of Proposition 4.3 (conditioning on S1, weights 1/k^2), pp. 68-70; exponential-moment (Chernoff) bounds of Appendix D in place of Hoeffding's inequality

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Fast-rate, near-optimal-constant version of Theorem 4.4 (cross-validation versus SRM)
(Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4,
Theorem 4.4, eq. (4.7) and their proofs, pp. 69-70): for `0 < ε ≤ 1`, if the CV index has validation
error no larger than that of the SRM index, then with probability at least `1 − δ`,
`R(h_cv) ≤ (1+ε)² R(h_srm) + (1+ε)² log(π² kcv² / (3δ))/(2ε m₂) + (1+ε) log(2/δ)/(ε m₂)`. -/
theorem cv_versus_srm_one_plus_eps_bound {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (m1 m2 : ℕ) (hm2 : 0 < m2) (g : (Fin m1 → X) → ℕ → X → Y)
    (hA : ∀ S1 k, MeasurableSet {x | g S1 k x ≠ c x})
    (ksrm : (Fin m1 → X) → ℕ) (kcv : (Fin m1 → X) → (Fin m2 → X) → ℕ)
    (hkcv1 : ∀ S1 S2, 1 ≤ kcv S1 S2)
    (hkcv : ∀ S1 S2, EmpiricalError S2 c (g S1 (kcv S1 S2)) ≤ EmpiricalError S2 c (g S1 (ksrm S1)))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤
      (Measure.prod (Measure.pi (fun _ : Fin m1 => D)) (Measure.pi (fun _ : Fin m2 => D))
        {p : (Fin m1 → X) × (Fin m2 → X) |
          GeneralizationError D c (g p.1 (kcv p.1 p.2)) ≤
            (1 + ε) ^ 2 * GeneralizationError D c (g p.1 (ksrm p.1)) +
            (1 + ε) ^ 2 * Real.log (Real.pi ^ 2 * (kcv p.1 p.2 : ℝ) ^ 2 / (3 * δ)) / (2 * ε * m2) +
            (1 + ε) * Real.log (2 / δ) / (ε * m2)}).toReal := by sorry

end FoundationsML.ModelSelection
