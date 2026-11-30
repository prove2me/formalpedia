-- Prove2me | Theorems.hex_09.hex_68.Thm_FoundationsML_ModelSelection_srm_uniform_bound_pi_sq_div_six
-- name    : FoundationsML.ModelSelection.srm_uniform_bound_pi_sq_div_six
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:42:48.144998+00:00
-- url     : https://prove2.me/theorems/0968d223-821f-47c9-ac9f-76f03390bd91
-- title:
--   Uniform SRM bound: w.p. $\ge1-\delta$, $R(h)\le F_{k(h)}(h)+\sqrt{\log(\pi^2/(6\delta))/(2m)}$ for all $h\in H$
-- statement:
--   A uniform high-probability bound over the union $H=\bigcup_kH_k$ with complexity-dependent penalty, in the form used by SRM.
--
--   Let $D$ be a distribution on $\mathcal X$ and $c:\mathcal X\to\{-1,+1\}$ a measurable target. Let $(H_k)_{k\ge1}$ be nested sets of measurable $\{-1,+1\}$-valued hypotheses, each pointwise separable and with an empirical Rademacher complexity that is a measurable function of the sample. Let $k(h)$ be the least index with $h\in H_k$ and $m\ge1$. Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, simultaneously for all $h\in H$,
--   $$R(h)\le\widehat R_S(h)+\mathfrak R_m\big(H_{k(h)}\big)+\sqrt{\frac{\log k(h)}{m}}+\sqrt{\frac{\log\frac{\pi^2}{6\delta}}{2m}}.$$
--
--   The right-hand side, minus the last term, is the SRM objective $F_{k(h)}(h)$. The bound says that SRM minimizes a valid upper bound on the generalization error, uniformly over the countable union. It is the $\delta$-form of inequality (4.5) with its exact constant $\pi^2/6$ (`srm_deviation_tail_bound_pi_sq_div_six`). With the book's constant $2$, the last term would be $\sqrt{\log(2/\delta)/(2m)}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, inequality (4.5) and the union-bound display (p. 66)

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Uniform SRM bound from inequality (4.5) (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, proof of Theorem 4.2, p. 66), with the exact union-bound
constant: with probability at least `1 − δ`, for every `h ∈ H = ⋃ H_k`,
`R(h) ≤ R̂_S(h) + 𝔑_m(H_{k(h)}) + sqrt(log k(h) / m) + sqrt(log(π²/(6δ)) / (2m))`. -/
theorem srm_uniform_bound_pi_sq_div_six {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) →
        GeneralizationError D c h ≤ EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m) +
          Real.sqrt (Real.log (Real.pi ^ 2 / (6 * δ)) / (2 * m))}).toReal := by sorry

end FoundationsML.ModelSelection
