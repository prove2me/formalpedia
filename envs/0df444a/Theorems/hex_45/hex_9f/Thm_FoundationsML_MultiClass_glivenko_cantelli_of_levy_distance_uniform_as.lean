-- Prove2me | Theorems.hex_45.hex_9f.Thm_FoundationsML_MultiClass_glivenko_cantelli_of_levy_distance_uniform_as
-- name    : FoundationsML.MultiClass.glivenko_cantelli_of_levy_distance_uniform_as
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:19.890186+00:00
-- url     : https://prove2.me/theorems/459f4be3-f533-5da7-9f64-bdb89cc6f300
-- title:
--   $\|P_n-P\|_{\mathcal F}\le(2M+1)\sup_f L(F_{n,f},F_f)$ and Lévy convergence implies Glivenko–Cantelli (Koltchinskii–Panchenko (4.6), Thm 7)
-- statement:
--   This is inequality (4.6) of Koltchinskii and Panchenko, together with the implication (ii) $\Rightarrow$ (i) of their Theorem 7, for uniformly bounded classes. Uniform convergence of empirical distribution functions in Lévy distance forces the Glivenko–Cantelli property.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $M>0$, and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions $f_j:S\to[-M,M]$. For a sample $X_1,\dots,X_n$ ($n\ge1$) let $P_n=n^{-1}\sum_i\delta_{X_i}$, $F_f(y)=P\{f\le y\}$, $F_{n,f}(y)=P_n\{f\le y\}$, and let $L$ be the Lévy distance,
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}.
--   $$
--   Then:
--
--   1. for every $n\ge1$ and every sample,
--   $$
--   \|P_n-P\|_{\mathcal F}=\sup_{f\in\mathcal F}|P_nf-Pf|\ \le\ (2M+1)\sup_{f\in\mathcal F}L(F_{n,f},F_f);
--   $$
--   2. if $X_1,X_2,\dots$ are i.i.d. with law $P$ and $\sup_{f\in\mathcal F}L(F_{n,f},F_f)\to0$ almost surely, then $\|P_n-P\|_{\mathcal F}\to0$ almost surely, i.e. $\mathcal F\in GC(P)$.
--
--   Inequality 1 is (4.6) with the explicit constant $c(M)=2M+1$. Together with the implication (i) $\Rightarrow$ (ii), statement 2 shows that for uniformly bounded classes the Glivenko–Cantelli property is equivalent to almost sure uniform convergence of the empirical distribution functions in Lévy distance.
--
--   **Formalization Note** The class is indexed by a countable type. The i.i.d. sequence is modeled by `Measure.infinitePi`, and $P_n$ uses the first $n$ coordinates.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, Section 4, inequality (4.6) and Theorem 7 implication (ii)=>(i) (proof on p. 19), for uniformly bounded countable classes

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem glivenko_cantelli_of_levy_distance_uniform_as {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ n : ℕ, 0 < n → ∀ X : Fin n → S,
      (⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, F j (X i) - ∫ x, F j x ∂P|) ≤
        (2 * M + 1) * ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)) ∧
    ((∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) →
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
        Tendsto (fun n : ℕ => ⨆ j : ι,
          |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0)) := by sorry

end FoundationsML.MultiClass
