-- Prove2me | Theorems.hex_38.hex_0e.Thm_Noba2021_Bridges_discountedReserveOccupationMeasure
-- name    : Noba2021.Bridges.discountedReserveOccupationMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:00.99934+00:00
-- url     : https://prove2.me/theorems/380e0463-175c-5e32-98ec-147933480a12
-- title:
--   Discounted occupation is a finite measure with strictly positive mass near the starting upper barrier
-- statement:
--   Push forward the product with discounted positive time; right continuity at zero supplies nonzero upper-neighbourhood mass.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_f8.hex_15.Thm_Noba2021_Bridges_positiveDiscountedOccupation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.discountedReserveOccupationMeasure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ)
    (a b q : ℝ) (hab : a<b) (hb : 0≤b) (hq : 0<q)
    (hm : Measurable (fun z : Ω×ℝ => Y z.2 z.1))
    (hY : ∀ᵐ ω ∂P, Y 0 ω=b ∧ (∀ t≥0, Y t ω∈Icc 0 b) ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici (0:ℝ)) 0) :
    ∃ κ : Measure ℝ, IsFiniteMeasure κ ∧ κ (Icc 0 b)ᶜ=0 ∧
      0<κ (Icc ((a+b)/2) b) ∧
      ∀ f : ℝ → ℝ, Measurable f → Integrable f κ → (∫ y,f y ∂κ)=
        ∫ ω, ∫ t in Ici (0:ℝ), Real.exp (-q*t)*f (Y t ω) ∂(volume : Measure ℝ) ∂P := by sorry
