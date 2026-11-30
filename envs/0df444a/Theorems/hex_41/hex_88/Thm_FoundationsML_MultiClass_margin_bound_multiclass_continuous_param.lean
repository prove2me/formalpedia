-- Prove2me | Theorems.hex_41.hex_88.Thm_FoundationsML_MultiClass_margin_bound_multiclass_continuous_param
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_continuous_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:12.620622+00:00
-- url     : https://prove2.me/theorems/418827c2-5b0e-5c6f-bc36-adc700276a37
-- title:
--   Theorem 9.2 for continuously parametrized hypothesis sets
-- statement:
--   Theorem 9.2, the multi-class margin bound, holds verbatim, with only the measurability of $\widehat{\mathfrak R}_S(\Pi_1(H))$ assumed, for every hypothesis set that is continuously parametrized by a separable, first-countable parameter space.
--
--   Let $\Theta$ be a separable first-countable topological space (e.g. a separable metric space such as a subset of $\mathbb R^d$), and let $\theta\mapsto h_\theta$ map $\Theta$ into $\mathbb R^{\mathcal X\times\mathcal Y}$, $\mathcal Y=\{1,\dots,k\}$, $k\ge2$, such that for every fixed $(x,y)$ the map $\theta\mapsto h_\theta(x,y)$ is continuous. Let $H=\{h_\theta:\theta\in\Theta\}$ and assume:
--
--   1. $H$ is uniformly bounded;
--   2. each section $x\mapsto h_\theta(x,y)$ is measurable;
--   3. the target labeling $f$ is measurable;
--   4. $S\mapsto\widehat{\mathfrak R}_S(\Pi_1(H))$ is measurable.
--
--   Fix $\rho>0$ and $m\ge1$. Then for any $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, for all $h\in H$:
--   $$
--   R(h)\le\widehat R_{S,\rho}(h)+\frac{4k}{\rho}\,\mathfrak R_m(\Pi_1(H))+\sqrt{\frac{\log\frac1\delta}{2m}} .
--   $$
--
--   This covers most parametric families used in practice: linear and kernel scorers with parameters in a ball, and neural networks with continuous activations and parameters in $\mathbb R^d$. For these families the book's implicit measurability assumption (footnote 3, p. 30) is automatic.
--
--   **Formalization Note** $\Theta$ carries `SeparableSpace` and `FirstCountableTopology`, and $H$ is `Set.range param`. The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Theorem 9.2 (9.10), p. 217; footnote 3, p. 30 (measurability of suprema)

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem margin_bound_multiclass_continuous_param
    {X Θ : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    [TopologicalSpace Θ] [TopologicalSpace.SeparableSpace Θ] [FirstCountableTopology Θ]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (param : Θ → (X × Fin k → ℝ))
    (hcont : ∀ z : X × Fin k, Continuous (fun θ => param θ z))
    (hHb : ∃ M : ℝ, ∀ θ : Θ, ∀ z : X × Fin k, |param θ z| ≤ M)
    (hHmeas : ∀ θ : Θ, ∀ y : Fin k, Measurable (fun x => param θ (x, y)))
    (m : ℕ) (hm : 0 < m)
    (hHsup : Measurable (fun S : Fin m → X =>
      EmpiricalRademacherComplexity (Proj1 (Set.range param)) S))
    (ρ : ℝ) (hρ : 0 < ρ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ Set.range param, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h +
          (4 * (k : ℝ) / ρ) * RademacherComplexity D (Proj1 (Set.range param)) m +
          Real.sqrt (Real.log (1 / δ) / (2 * m))}).toReal := by sorry

end FoundationsML.MultiClass
