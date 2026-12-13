-- Prove2me | Theorems.hex_03.hex_84.Thm_RefractedLevy2010_Bridges_completeCommonApproximation
-- name    : RefractedLevy2010.Bridges.completeCommonApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:32.567052+00:00
-- url     : https://prove2.me/theorems/0384ab00-b2f8-5738-b863-70a62b9323a2
-- title:
--   Complete and right-continuously augment all the approximating models on one common space
-- statement:
--   Complete and right-continuously augment all the approximating models on one common space.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

universe u

theorem RefractedLevy2010.Bridges.completeCommonApproximation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {Fn : ℕ → Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (X : SpectrallyNegativeLevy P F) (Xn : ∀ n,SpectrallyNegativeLevy P (Fn n))
    (δ : ℝ) (hA : StrongApprox X Xn δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢) (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      𝒢.IsRightContinuous ∧ (∀ n,(𝒢n n).IsRightContinuous) ∧
      (∀ B : Set Ω',Q B=0 → MeasurableSet[𝒢 0] B) ∧
      (∀ n (B : Set Ω'),Q B=0 → MeasurableSet[𝒢n n 0] B) ∧
      ¬ Y.BoundedVariation ∧ X.ψ=Y.ψ ∧
      IdentDistrib (fun ω t=>X.X t ω) (fun ω t=>Y.X t ω) P Q ∧ StrongApprox Y Yn δ  := by sorry
