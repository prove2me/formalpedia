-- Prove2me | Theorems.hex_3d.hex_2c.Thm_Kyprianou_Ch06_Bridges_geometricLevyGridSignedEpochPairsV2
-- name    : Kyprianou.Ch06.Bridges.geometricLevyGridSignedEpochPairsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:02:18.186388+00:00
-- url     : https://prove2.me/theorems/3d2c74fe-438b-5610-88d9-fb2ec8ea2c92
-- title:
--   Geometric Lévy grid signed epoch-height laws
-- statement:
--   Apply the geometric-time signed random-walk factor theorem to deterministic mesh samples of the Lévy path. The strict exponential grid horizon has the exact geometric law and is independent of iid sampled increments. Scale the integer epochs to real times, preserving independence and the complementary first-minimum reversal law.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Exact signed epoch-height independence and reversal for a positive mesh
of a general Lévy process, stopped strictly before an independent exponential
clock. Last maximum and first minimum are the complementary tie convention. -/
theorem Kyprianou.Ch06.Bridges.geometricLevyGridSignedEpochPairsV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := fun w => Nat.ceil ((e w : Real)/(d : Real))-1
    let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
    let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
    let pos := fun w => ((G w : Real)*(d : Real), S (G w) w)
    let neg := fun w => (((Gamma w-G w : Nat) : Real)*(d : Real),
      S (Gamma w) w-S (G w) w)
    let rev := fun w => ((D w : Real)*(d : Real), S (D w) w)
    Measurable pos ∧ Measurable neg ∧ Measurable rev ∧
      IndepFun pos neg P ∧ Measure.map neg P = Measure.map rev P := by
  sorry
