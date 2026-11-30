-- Prove2me | Theorems.hex_37.hex_96.Thm_FoundationsML_MultiClass_levy_distance_uniform_rademacher_bound_window
-- name    : FoundationsML.MultiClass.levy_distance_uniform_rademacher_bound_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:39:40.605666+00:00
-- url     : https://prove2.me/theorems/379664b2-3b22-5dab-8e5b-b45aad33bcc3
-- title:
--   Lévy-distance bound with free window: $\sup_f L\le\delta\vee(\frac4\delta(\mathbb E\|R_n\|+Mn^{-1/2})+t/\sqrt n)$ w.p. $\ge1-e^{-2t^2}$
-- statement:
--   This is the general-window form of the bound in Theorem 10 of Koltchinskii and Panchenko, the step "arguing the same way as in the proof of Theorem 10" in their proof of Theorem 9. The smoothing window $\delta$ is a free parameter, so the bound can be combined with any estimate of the complexity of the smoothed class.
--
--   Let $(S,\mathcal A,P)$ be a probability space, $M>0$, and $\mathcal F=\{f_j : j\in J\}$ a countable nonempty family of measurable functions $f_j:S\to[-M,M]$. Let $X_1,\dots,X_n$ ($n\ge1$) be i.i.d. with law $P$, $P_n=n^{-1}\sum_i\delta_{X_i}$, $F_f(y)=P\{f\le y\}$, $F_{n,f}(y)=P_n\{f\le y\}$, and let $L$ be the Lévy distance,
--   $$
--   L(F,G)=\inf\{\varepsilon>0:\ F(t)\le G(t+\varepsilon)+\varepsilon,\ G(t)\le F(t+\varepsilon)+\varepsilon\ \ \forall t\}.
--   $$
--   Let $\mathbb E\|R_n\|_{\mathcal F}=\mathbb E\sup_{f}|n^{-1}\sum_i\varepsilon_if(X_i)|$ with i.i.d. Rademacher signs $\varepsilon_i$. Then for every window $\delta>0$ and every $t>0$,
--   $$
--   \mathbb P\Big\{\sup_{f\in\mathcal F}L(F_{n,f},F_f)>\delta\vee\Big(\frac4\delta\Big(\mathbb E\|R_n\|_{\mathcal F}+\frac M{\sqrt n}\Big)+\frac t{\sqrt n}\Big)\Big\}\le\exp\{-2t^2\}.
--   $$
--
--   The window $\delta$ is the price in Lévy distance of replacing the indicator of $\{f\le y\}$ by a $1/\delta$-Lipschitz ramp, and $\frac4\delta(\mathbb E\|R_n\|_{\mathcal F}+Mn^{-1/2})$ bounds twice the Rademacher complexity of the class of ramps. The choice $\delta=2\sqrt{\mathbb E\|R_n\|_{\mathcal F}+Mn^{-1/2}}$ recovers Theorem 10.
--
--   **Formalization Note** The class is indexed by a countable type, so all suprema are measurable. The expectation over the signs is the exact average over $\{\pm1\}^n$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) 2002, https://arxiv.org/abs/math/0405343, proof of Theorem 10 (p. 17-18, eq. (4.3)) and proof of Theorem 9 second statement (p. 20: 'sup L <= delta v (...) + t/sqrt n'); countable classes

import Mathlib
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset

theorem levy_distance_uniform_rademacher_bound_window {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (M : ℝ) (hM : 0 < M) (hFb : ∀ j x, |F j x| ≤ M) (n : ℕ) (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 < t) :
    let Rn : ℝ := ∫ X, (2 ^ n : ℝ)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * F j (X i)|
        ∂(Measure.pi fun _ : Fin n => P)
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (Measure.pi fun _ : Fin n => P)
      {X : Fin n → S | max δ (4 / δ * (Rn + M / Real.sqrt n) + t / Real.sqrt n) <
        ⨆ j : ι, Lev
          (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i => F j (X i) ≤ y).card : ℝ))
          (fun y => (P {x | F j x ≤ y}).toReal)} ≤
      ENNReal.ofReal (Real.exp (-2 * t ^ 2)) := by sorry

end FoundationsML.MultiClass
