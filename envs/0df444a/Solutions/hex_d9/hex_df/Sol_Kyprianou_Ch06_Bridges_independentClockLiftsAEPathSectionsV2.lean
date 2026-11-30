-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.independentClockLiftsAEPathSectionsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:29:50.006719+00:00
-- url     : https://prove2.me/submissions/4e1a5b80-b1a4-46ae-bafb-8ac0880f9a69

import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measurable path event holding almost surely at each deterministic
time also holds at an independent random time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (A : Set (NNReal × (NNReal → Real))) (hA : MeasurableSet A)
    (hfixed : ∀ t, ∀ᵐ w ∂P, (t,fun s => X s w) ∈ A) :
    ∀ᵐ w ∂P, (e w,fun s => X s w) ∈ A := by
  let path (w : Omega) (t : NNReal) := X t w
  have hp : Measurable path := measurable_pi_lambda _ hX
  have hi : IndepFun e path P :=
    Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence P X e hX he hind
  have hj := hi.map_prod_eq_prod_map_map he.aemeasurable hp.aemeasurable
  letI : IsProbabilityMeasure (P.map e) := Measure.isProbabilityMeasure_map he.aemeasurable
  letI : IsProbabilityMeasure (P.map path) := Measure.isProbabilityMeasure_map hp.aemeasurable
  have hsection (t : NNReal) :
      (P.map path) (Prod.mk t ⁻¹' Aᶜ) = 0 := by
    rw [Measure.map_apply hp (measurable_prodMk_left hA.compl)]
    exact ae_iff.mp (hfixed t)
  apply ae_iff.mpr
  change P ((fun w => (e w,path w)) ⁻¹' Aᶜ) = 0
  rw [← Measure.map_apply (he.prodMk hp) hA.compl, hj,
    Measure.prod_apply hA.compl]
  have hsection' (t : NNReal) : (P.map path) (Prod.mk t ⁻¹' A)ᶜ = 0 := hsection t
  calc
    _ = ∫⁻ x : NNReal, (0 : ENNReal) ∂(P.map e) := lintegral_congr (fun x => hsection' x)
    _ = 0 := lintegral_zero
