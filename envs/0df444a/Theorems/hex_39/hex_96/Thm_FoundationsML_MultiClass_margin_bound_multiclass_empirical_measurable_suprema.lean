-- Prove2me | Theorems.hex_39.hex_96.Thm_FoundationsML_MultiClass_margin_bound_multiclass_empirical_measurable_suprema
-- name    : FoundationsML.MultiClass.margin_bound_multiclass_empirical_measurable_suprema
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:37.538349+00:00
-- url     : https://prove2.me/theorems/39960e23-0c27-4d61-b58c-35f8b3470937
-- title:
--   Multi-class margin bound with empirical Rademacher complexity (measurable suprema)
-- statement:
--   This is the data-dependent form of the multi-class margin bound (Theorem 9.2), under the book's standing assumption that suprema over function classes are measurable.
--
--   Let $D$ be a distribution on $\mathcal X$, $f:\mathcal X\to\mathcal Y=\{1,\dots,k\}$ ($k\ge2$) a measurable target labeling, and $H\subseteq\mathbb R^{\mathcal X\times\mathcal Y}$ a bounded hypothesis set with measurable sections $h(\cdot,y)$. Fix $\rho>0$ and $m\ge1$. Write $\rho_h(x,y)=h(x,y)-\max_{y'\ne y}h(x,y')$ for the multi-class margin, $\Phi_\rho$ for the $\rho$-margin loss, and $L_h(x)=\Phi_\rho(\rho_h(x,f(x)))$. Assume the following suprema over $h\in H$ are measurable functions of the samples:
--
--   1. the uniform deviation $S\mapsto\sup_{h\in H}\bigl(\mathbb E_D[L_h]-\widehat R_{S,\rho}(h)\bigr)$;
--   2. the ghost-sample supremum $(S,S')\mapsto\sup_{h\in H}\frac1m\sum_{i=1}^m\bigl(L_h(x_i')-L_h(x_i)\bigr)$;
--   3. for each sign vector $\sigma\in\{\pm1\}^m$, the supremum $S\mapsto\sup_{h\in H}\frac1m\sum_{i=1}^m\sigma_iL_h(x_i)$.
--
--   Then for every $\delta\in(0,1)$, with probability at least $1-\delta$ over $S\sim D^m$, every $h\in H$ satisfies
--   $$
--   R(h)\le\widehat R_{S,\rho}(h)+\frac{4k}{\rho}\,\widehat{\mathfrak R}_S(\Pi_1(H))+3\sqrt{\frac{\log\frac2\delta}{2m}} .
--   $$
--
--   Here $\Pi_1(H)=\{x\mapsto h(x,y):h\in H,\ y\in\mathcal Y\}$ and $\widehat{\mathfrak R}_S$ is the empirical Rademacher complexity. The book's Theorem 9.2 states the bound (9.10) with the expected complexity $\mathfrak R_m(\Pi_1(H))$. This variant replaces it with the empirical complexity, as in the second inequality of the binary margin bound (Theorem 5.8), by using inequality (3.4) of Theorem 3.3 in place of (3.3). The right-hand side can then be computed from the sample. The measurability assumptions follow footnote 3 on p. 30.
--
--   **Formalization Note** The probability of the event is its outer measure under `Measure.pi`, converted to a real number.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Theorem 9.2 (9.10) p. 217 with its proof pp. 217-219, combined with Theorem 3.3 inequality (3.4) p. 31 (empirical variant as in Theorem 5.8); measurability per footnote 3, p. 30

import Definitions.hex_5a.hex_e4.Def_FoundationsML_MultiClass_GeneralizationError_v2
import Definitions.hex_9c.hex_12.Def_FoundationsML_MultiClass_EmpiricalMarginLoss_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_41.hex_15.Def_FoundationsML_MultiClass_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.MultiClass

theorem margin_bound_multiclass_empirical_measurable_suprema
    {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (k : ℕ) (hk : 2 ≤ k) (f : X → Fin k) (hf : Measurable f) (H : Set (X × Fin k → ℝ))
    (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z : X × Fin k, |h z| ≤ M)
    (hHmeas : ∀ h ∈ H, ∀ y : Fin k, Measurable (fun x => h (x, y)))
    (m : ℕ) (hm : 0 < m) (ρ : ℝ) (hρ : 0 < ρ)
    (hΦ : Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (∫ x, MarginLossFunction ρ (MarginFunction h x (f x)) ∂D) - EmpiricalMarginLoss ρ S f h) '' H)))
    (hghost : Measurable (fun Z : (Fin m → X) × (Fin m → X) => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (MarginLossFunction ρ (MarginFunction h (Z.2 i) (f (Z.2 i))) -
        MarginLossFunction ρ (MarginFunction h (Z.1 i) (f (Z.1 i))))) '' H)))
    (hrad : ∀ σ : Fin m → Bool, Measurable (fun S : Fin m → X => sSup ((fun h : X × Fin k → ℝ =>
      (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) *
        MarginLossFunction ρ (MarginFunction h (S i) (f (S i)))) '' H)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) ≤ (Measure.pi (fun _ : Fin m => D)
      {S : Fin m → X | ∀ h ∈ H, GeneralizationError D f h ≤
        EmpiricalMarginLoss ρ S f h + (4 * (k : ℝ) / ρ) * EmpiricalRademacherComplexity (Proj1 H) S +
          3 * Real.sqrt (Real.log (2 / δ) / (2 * m))}).toReal
 := by sorry

end FoundationsML.MultiClass
