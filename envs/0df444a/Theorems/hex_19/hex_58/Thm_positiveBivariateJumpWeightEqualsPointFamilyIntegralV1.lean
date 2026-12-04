-- Prove2me | Theorems.hex_19.hex_58.Thm_positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
-- name    : positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:10:05.367645+00:00
-- url     : https://prove2.me/theorems/19588bc5-85eb-59d2-806a-f19b6448231d
-- title:
--   The selected positive bivariate jump weight equals the marked point-family integral
-- statement:
--   If a canonical marked point family realizes each positive-height jump and its active times are distinct, a weighted sum over the selected jump times equals the same weighted integral against the point random measure.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_15.hex_a5.Thm_Kyprianou_Ch05_pointFamilyPairLIntegralV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal
set_option autoImplicit false
open Classical

theorem positiveBivariateJumpWeightEqualsPointFamilyIntegralV1
    {Ω : Type}
    (K : ℕ → Ω → ℕ) (Z : ℕ → ℕ → Ω → ℝ × (ℝ × ℝ)) (w : Ω)
    (X Y : NNReal → ℝ)
    (At Ah : Set ℝ) (hAt : MeasurableSet At) (hAh : MeasurableSet Ah)
    (hPos : ∀ z ∈ Ah, 0 < z)
    (h : NNReal) (f : ℝ → ENNReal) (hf : Measurable f)
    (hInj : ∀ i j : ℕ × ℕ, i.2 < K i.1 w → j.2 < K j.1 w →
      (Z i.1 i.2 w).1 = (Z j.1 j.2 w).1 → i = j)
    (hMark : ∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
      let s := (Z i.1 i.2 w).1.toNNReal
      (X s-Function.leftLim X s,Y s-Function.leftLim Y s) = (Z i.1 i.2 w).2)
    (hCover : ∀ s : NNReal, 0 < s → 0 < Y s-Function.leftLim Y s →
      ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ)) :
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧
      X s-Function.leftLim X s ∈ At ∧ Y s-Function.leftLim Y s ∈ Ah
      then f s else 0) =
      ∫⁻ z : ℝ × (ℝ × ℝ) in Ioc (0:ℝ) (h:ℝ) ×ˢ (At ×ˢ Ah),
        f z.1 ∂(poissonRandomMeasure K Z w) := by sorry
