-- Prove2me | Theorems.hex_23.hex_9a.Thm_FiniteEnergyPlane_eLpNorm_restrict_le_add_of_subset_union
-- name    : FiniteEnergyPlane.eLpNorm_restrict_le_add_of_subset_union
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:51:11.742564+00:00
-- url     : https://prove2.me/theorems/239a03eb-a1a3-5d70-885b-648c5dadd8a5
-- title:
--   Subadditivity of the restricted L^q seminorm over a cover by two measurable sets
-- statement:
--   Let $(\alpha,\mu)$ be a measure space, $F$ a normed group, $1\le q\le\infty$, and $f:\alpha\to F$ a.e. strongly measurable. If $R,K_1,K_2$ are measurable sets with $R\subseteq K_1\cup K_2$, then
--   $$\|f\|_{L^q(\mu|_R)}\le\|f\|_{L^q(\mu|_{K_1})}+\|f\|_{L^q(\mu|_{K_2})}.$$
--
--   Role: lets a local $L^q$ bound on a region be assembled from bounds on two overlapping pieces (for example an interior compact set and a boundary strip).
--
--   **Formalization Note** The seminorm is `eLpNorm f q (μ.restrict R)` with values in `ℝ≥0∞`; no integrability of $f$ is assumed (both sides may be $\infty$).
-- source:
--   Standard (Minkowski inequality)

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Subadditivity of the restricted `L^q` seminorm over a two-set cover, `1 ≤ q`. If `R ⊆ K₁ ∪ K₂`
(all measurable), then `‖f‖_{L^q(μ|R)} ≤ ‖f‖_{L^q(μ|K₁)} + ‖f‖_{L^q(μ|K₂)}`. -/
theorem eLpNorm_restrict_le_add_of_subset_union {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) {f : α → F} (hf : AEStronglyMeasurable f μ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R K₁ K₂ : Set α} (hR : MeasurableSet R) (h₁ : MeasurableSet K₁)
    (h₂ : MeasurableSet K₂) (hsub : R ⊆ K₁ ∪ K₂) :
    eLpNorm f q (μ.restrict R) ≤ eLpNorm f q (μ.restrict K₁) + eLpNorm f q (μ.restrict K₂) := by
  sorry

end FiniteEnergyPlane
