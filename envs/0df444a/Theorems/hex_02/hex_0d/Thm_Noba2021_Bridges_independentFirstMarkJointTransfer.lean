-- Prove2me | Theorems.hex_02.hex_0d.Thm_Noba2021_Bridges_independentFirstMarkJointTransfer
-- name    : Noba2021.Bridges.independentFirstMarkJointTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:31.109917+00:00
-- url     : https://prove2.me/theorems/020d47ff-a397-5408-ad8c-d75c95f8d5b9
-- title:
--   Independent core and the first marked arrival have the exact three-factor law
-- statement:
--   Map the mark component under the product law and retain the independent core path.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.independentFirstMarkJointTransfer {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure Ξ) [IsProbabilityMeasure R]
    (T J : Ξ → ℝ) (hT : AEMeasurable T R) (hJ : AEMeasurable J R)
    (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hLaw : R.map (fun ω => (T ω,J ω))=ρ.prod μ)
    (g : Ω×(ℝ×ℝ) → ℝ) (hg : Measurable g) :
    (∫ p : Ω×Ξ,g (p.1,(T p.2,J p.2)) ∂P.prod R)=
      (∫ z : Ω×(ℝ×ℝ),g z ∂P.prod (ρ.prod μ)) := by sorry
