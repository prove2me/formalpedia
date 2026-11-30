-- Prove2me | Theorems.hex_44.hex_3a.Thm_FoundationsML_MultiClass_adaboost_mr_margin_bound
-- name    : FoundationsML.MultiClass.adaboost_mr_margin_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:30:20.322634+00:00
-- url     : https://prove2.me/theorems/443a2c3a-e462-52ef-924a-0cd0df459682
-- title:
--   Margin bound for AdaBoost.MR combinations (Exercise 9.4(d))
-- statement:
--   This answers Exercise 9.4(d): a margin-based generalization bound for the combined hypotheses produced by AdaBoost.MR, obtained from the margin form of Exercise 9.4(b) and the multi-class margin bound of this chapter.
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge2$, $f:\mathcal X\to\mathcal Y$ a measurable target labeling, and $h_1,\dots,h_N:\mathcal X\times\mathcal Y\to[-1,1]$ base hypotheses with measurable sections. For $\beta\in\mathbb R^N$ put $f_\beta=\sum_{j=1}^N\beta_jh_j$, and let
--   $$
--   H=\Bigl\{f_\beta:\ \textstyle\sum_j|\beta_j|\le1\Bigr\}
--   $$
--   be the $\ell_1$-normalized combinations, as obtained from AdaBoost.MR by normalizing $\bar\alpha$ by $\|\bar\alpha\|_1$. Assume $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$ is measurable. Fix $\rho>0$ and $m\ge1$. Then for any $\delta\in(0,1)$, with probability at least $1-\delta$ over $S=(x_1,\dots,x_m)\sim D^m$, every $\beta$ with $\|\beta\|_1\le1$ satisfies
--   $$
--   R(f_\beta)\le\frac{e^\rho}{m}\sum_{i=1}^m\sum_{l\ne y_i}e^{-(f_\beta(x_i,y_i)-f_\beta(x_i,l))}+\frac{4k}{\rho}\,\mathfrak R_m(\Pi_1(H))+\sqrt{\frac{\log\frac1\delta}{2m}},
--   $$
--   where $y_i=f(x_i)$.
--
--   For $\beta=\bar\alpha/\|\bar\alpha\|_1$, the first term is $\frac{e^\rho}{m}F(\bar\alpha/\|\bar\alpha\|_1)$ with $F$ the AdaBoost.MR objective (9.26). So minimizing the normalized objective controls the multi-class generalization error. The book's base hypotheses take values in $\{-1,+1\}$, a special case of the $[-1,1]$-valued ones here.
--
--   **Formalization Note** The probability of the event is its outer measure under `Measure.pi`, converted to a real number. No measurability beyond that of $\widehat{\mathfrak R}_S(\Pi_1(H))$ is assumed, because $H$ is continuously parametrized by the separable $\ell_1$ ball.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Exercise 9.4(b),(d), p. 238, objective (9.26), with Theorem 9.2 (9.10), p. 217

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem adaboost_mr_margin_bound
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f)
    (N : ℕ) (h : Fin N → X × Fin k → ℝ) (hb : ∀ j z, |h j z| ≤ 1)
    (hmeas : ∀ j (y : Fin k), Measurable (fun x => h j (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity
      (Proj1 {g : X × Fin k → ℝ | ∃ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 ∧
        g = fun z => ∑ j, β j * h j z}) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 →
        GeneralizationError D f (fun z => ∑ j, β j * h j z) ≤
          (Real.exp ρ / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (f (S i)),
            Real.exp (-((∑ j, β j * h j (S i, f (S i))) - ∑ j, β j * h j (S i, l))) +
          (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 {g : X × Fin k → ℝ |
            ∃ β : Fin N → ℝ, ∑ j, |β j| ≤ 1 ∧ g = fun z => ∑ j, β j * h j z}) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
