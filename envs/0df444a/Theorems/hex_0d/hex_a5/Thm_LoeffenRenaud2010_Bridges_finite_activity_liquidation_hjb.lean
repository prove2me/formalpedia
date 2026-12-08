-- Prove2me | Theorems.hex_0d.hex_a5.Thm_LoeffenRenaud2010_Bridges_finite_activity_liquidation_hjb
-- name    : LoeffenRenaud2010.Bridges.finite_activity_liquidation_hjb
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:49:55.969104+00:00
-- url     : https://prove2.me/theorems/0da5f097-5282-5e11-b407-c882692c66f3
-- title:
--   The affine-penalty liquidation candidate satisfies the finite-activity HJB inequality
-- statement:
--   On positive reserves the candidate has slope one. Every jump changes value by at most K times the negative mark, and its magnitude is bounded by the mark magnitude, so the first jump moment supplies both integrability and the generator upper bound.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_activity_liquidation_hjb {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q S K : ℝ) (hq : 0 < q) (hK : 0 < K) (hK1 : K ≤ 1)
    (hσ : X.σ = 0)
    (hI0 : IntegrableOn (fun y : ℝ => y) (Iio (0 : ℝ)) X.ν)
    (hth : X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q)
    (x : ℝ) (hx : 0 < x) :
    let v := fun z : ℝ => S+K*z+(1-K)*max z 0
    deriv v x = 1 ∧ X.GeneratorIntegrable v x ∧ X.generator v x ≤ q*v x := by
  sorry
