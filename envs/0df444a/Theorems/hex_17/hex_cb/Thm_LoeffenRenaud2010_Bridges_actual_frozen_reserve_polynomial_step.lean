-- Prove2me | Theorems.hex_17.hex_cb.Thm_LoeffenRenaud2010_Bridges_actual_frozen_reserve_polynomial_step
-- name    : LoeffenRenaud2010.Bridges.actual_frozen_reserve_polynomial_step
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:50:31.057336+00:00
-- url     : https://prove2.me/theorems/17cba870-17bf-50f5-90a9-7159df37bcf1
-- title:
--   A finite signed exponential sum has the exact frozen-reserve transition
-- statement:
--   Expand the finite sum and apply the original weighted increment identity separately, retaining the sign of each coefficient.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal BigOperators _root_.Classical
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_frozen_reserve_polynomial_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    {ι : Type*} (I : Finset ι) (c θ : ι → ℝ) (hθ : ∀ i ∈ I, 0 ≤ θ i)
    (s t : ℝ≥0) (hst : s ≤ t) (x q : ℝ) (A : Set Ω)
    (hA : MeasurableSet[𝓕 s] A) :
    let p := fun z => ∑ i ∈ I, c i * Real.exp (θ i*z)
    let R := fun (r : ℝ≥0) w => x+X.X r w-rightLimit D s w
    let V := fun (r : ℝ≥0) w => Real.exp (-(q*(r:ℝ)))*p (R r w)
    let J := fun w => if w ∈ A then Real.exp (-(q*(s:ℝ))) *
      ∑ i ∈ I, c i*Real.exp (θ i*R s w) *
        (Real.exp (((t - s : ℝ≥0) : ℝ)*(X.ψ (θ i)-q))-1) else 0
    Integrable (fun w => if w ∈ A then V t w-V s w else 0) P ∧
      Integrable J P ∧
      (∫ w, if w ∈ A then V t w-V s w else 0 ∂P) = ∫ w, J w ∂P := by
  sorry
