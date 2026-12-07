-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_lamperti_measurable_of_clocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:16:21.047481+00:00
-- url     : https://prove2.me/submissions/d5d769f5-8571-4c92-9e18-d760b5e393b6

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (hζ : Measurable ζ)
    (hX : Measurable fun p : Time × Ω => X.path p.1 p.2)
    (hτ : Measurable (Levy.firstStrictNegative X.path))
    (hι : ∀ t : Time, Measurable (fun w => Clock.inverse (Clock.reciprocal X.path w) (t : Mass))) :
    Measurable (fun w t => lampertiForward X ζ w t) := by
  apply measurable_pi_lambda
  intro t
  let I := fun w => Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
  have hI : Measurable I := hι t
  have hι' : Measurable (fun w => (I w).toNNReal) := ENNReal.measurable_toNNReal.comp hI
  have hV : Measurable (fun w => ENNReal.ofReal (X.path (I w).toNNReal w)) :=
    ENNReal.measurable_ofReal.comp (hX.comp (hι'.prodMk measurable_id))
  have hN : MeasurableSet {w | ζ w ≠ ⊤ ∧ ζ w ≤ I w} :=
    ((hζ (measurableSet_singleton (⊤ : Mass))).compl).inter (measurableSet_le hζ hI)
  have hT : MeasurableSet {w | Levy.firstStrictNegative X.path w ≠ ⊤ ∧
        Levy.firstStrictNegative X.path w ≤ I w} :=
    ((hτ (measurableSet_singleton (⊤ : Mass))).compl).inter (measurableSet_le hτ hI)
  exact Measurable.ite hN measurable_const (Measurable.ite hT measurable_const
    (Measurable.ite (hI (measurableSet_singleton (⊤ : Mass))) measurable_const hV))
