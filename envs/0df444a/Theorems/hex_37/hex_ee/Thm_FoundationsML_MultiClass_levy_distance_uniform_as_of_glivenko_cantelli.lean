-- Prove2me | Theorems.hex_37.hex_ee.Thm_FoundationsML_MultiClass_levy_distance_uniform_as_of_glivenko_cantelli
-- name    : FoundationsML.MultiClass.levy_distance_uniform_as_of_glivenko_cantelli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:33:31.078869+00:00
-- url     : https://prove2.me/theorems/37ee7168-5f2c-57c8-b628-2d0e9aa6fda6
-- title:
--   Glivenko–Cantelli implies $\sup_f L(F_{n,f},F_f)\to0$ a.s. (Koltchinskii–Panchenko, Thm 7, bounded classes)
-- statement:
--   This is the implication (i) $\Rightarrow$ (ii) of Theorem 7 of Koltchinskii and Panchenko for uniformly bounded classes: if the class is Glivenko–Cantelli, then the empirical distribution functions of all its members converge to the true ones in Lévy distance, uniformly over the class, almost surely.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $M>0$, and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions $f_j:S\to[-M,M]$. Let $X_1,X_2,\dots$ be i.i.d. with law $P$, i.e. the coordinates of $S^{\mathbb N}$ under the product measure $P^{\mathbb N}$, and let $P_n=n^{-1}\sum_{i=1}^n\delta_{X_i}$. For $f\in\mathcal F$ let $F_f(y)=P\{f\le y\}$ and $F_{n,f}(y)=P_n\{f\le y\}$, and let
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}
--   $$
--   be the Lévy distance. If $\mathcal F\in GC(P)$, that is,
--   $$
--   \|P_n-P\|_{\mathcal F}=\sup_{f\in\mathcal F}|P_nf-Pf|\longrightarrow0\quad\text{a.s.},
--   $$
--   then
--   $$
--   \sup_{f\in\mathcal F}L(F_{n,f},F_f)\longrightarrow0\quad\text{a.s. as } n\to\infty .
--   $$
--
--   For a uniformly bounded class, condition (4.1) of Theorem 7 holds trivially and the truncated class $\mathcal F_M$ equals $\mathcal F$, so this is the content of (i) $\Rightarrow$ (ii) in that case. The hypothesis is only needed at the level $M$ of the uniform bound.
--
--   **Formalization Note** The class is indexed by a countable type, so all suprema are measurable. The i.i.d. sequence is modeled by `Measure.infinitePi`, and $P_n$ uses the first $n$ coordinates.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, Section 4, Theorem 7 (p. 17), implication (i)=>(ii) and its proof (p. 18), for uniformly bounded countable classes (F_M = F)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset Filter Topology

theorem levy_distance_uniform_as_of_glivenko_cantelli {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M)
    (hGC : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0)) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0) := by sorry

end FoundationsML.MultiClass
