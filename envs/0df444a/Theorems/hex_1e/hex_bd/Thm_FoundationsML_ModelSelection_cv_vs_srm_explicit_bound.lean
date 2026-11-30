-- Prove2me | Theorems.hex_1e.hex_bd.Thm_FoundationsML_ModelSelection_cv_vs_srm_explicit_bound
-- name    : FoundationsML.ModelSelection.cv_vs_srm_explicit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:22:16.401258+00:00
-- url     : https://prove2.me/theorems/1ebd8bf9-d0b5-53d4-8dcf-e54ff124d4b3
-- title:
--   Explicit CV bound: $R(f_{CV})-R(f_{SRM})\le2\sqrt{\log(4/\delta)/(2\alpha m)}+2\sqrt{\log(m+1)/(\alpha m)}$
-- statement:
--   The explicit cross-validation bound (Section 4.4, p. 70).
--
--   Let $m\ge1$, $\alpha>0$, $\delta\in\mathbb R$, and let $R_{CV}=R(f_{CV,S})$ and $R_{SRM}=R(f_{SRM,S_1})$ be the generalization errors of the cross-validation and SRM solutions, with selected indices $k_{CV}=k(f_{CV})\ge1$ and $k_{SRM}=k(f_{SRM})$. Suppose the bound of Theorem 4.4 holds,
--   $$R_{CV}-R_{SRM}\le2\sqrt{\frac{\log\max(k_{CV},k_{SRM})}{\alpha m}}+2\sqrt{\frac{\log\frac4\delta}{2\alpha m}},$$
--   and that $k_{CV}\le m+1$ and $k_{SRM}\le m+1$. Then
--   $$R_{CV}-R_{SRM}\le2\sqrt{\frac{\log\frac4\delta}{2\alpha m}}+2\sqrt{\frac{\log(m+1)}{\alpha m}}.$$
--
--   The book observes that when the empirical errors of the ERM solutions are decreasing before reaching zero, they vanish for all indices $n\ge m+1$ (see `erm_empirical_error_zero_beyond_sample_size`), so one may assume $k(f_{CV})\le m+1$ and $k(f_{SRM})\le m+1$. This theorem is the final step turning Theorem 4.4 into the explicit data-independent bound.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.4, p. 70, final display ('we obtain the following more explicit learning bound for cross-validation')

import Mathlib

namespace FoundationsML.ModelSelection

/-- The explicit learning bound for cross-validation (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.4, p. 70): when the indices selected
by CV and SRM satisfy `k(f_CV), k(f_SRM) ≤ m + 1`, the bound of Theorem 4.4 becomes
`R(f_CV) − R(f_SRM) ≤ 2 √(log(4/δ)/(2αm)) + 2 √(log(m+1)/(αm))`. -/
theorem cv_vs_srm_explicit_bound (RCV RSRM α δ : ℝ) (m kCV kSRM : ℕ) (hα : 0 < α) (hm : 0 < m)
    (hkCV : 1 ≤ kCV) (hkCVm : kCV ≤ m + 1) (hkSRMm : kSRM ≤ m + 1)
    (hbound : RCV - RSRM ≤
      2 * Real.sqrt (Real.log (max kCV kSRM : ℕ) / (α * m)) +
        2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m))) :
    RCV - RSRM ≤
      2 * Real.sqrt (Real.log (4 / δ) / (2 * α * m)) +
        2 * Real.sqrt (Real.log ((m : ℝ) + 1) / (α * m)) := by sorry

end FoundationsML.ModelSelection
