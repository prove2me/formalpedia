-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.conditionalAtomTailComplement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:59:27.5564+00:00
-- url     : https://prove2.me/submissions/0e4ba327-8d64-4e49-84f5-79db65214613

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- The conditional positive tail is the complement of the zero atom. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (E : Set Ω) (f : Ω → ℝ) (hE : NullMeasurableSet E P)
    (hf : AEMeasurable f P) (hn : ∀ᵐ w ∂P, w ∈ E → 0 ≤ f w)
    (hp : 0 < (P E).toReal) :
    (P {w | w ∈ E ∧ 0 < f w}).toReal / (P E).toReal =
      1 - (P {w | w ∈ E ∧ f w = 0}).toReal / (P E).toReal := by
  let ν := P.restrict E
  let A : Set Ω := {w | 0 < f w}
  let B : Set Ω := {w | f w = 0}
  have hm : AEMeasurable f ν := hf.mono_measure Measure.restrict_le_self
  have hnv : ∀ᵐ w ∂ν, 0 ≤ f w := (ae_restrict_iff'₀ hE).2 hn
  have hs : NullMeasurableSet A ν :=
    hm.nullMeasurableSet_preimage (measurableSet_Ioi (a := (0 : ℝ)))
  have he : Aᶜ =ᵐ[ν] B := by
    filter_upwards [hnv] with w hw
    change (¬ 0 < f w) = (f w = 0)
    exact propext ⟨fun h => le_antisymm (le_of_not_gt h) hw, fun h => by rw [h]; exact lt_irrefl 0⟩
  have hsum : ν A + ν B = ν univ := calc
    ν A + ν B = ν A + ν Aᶜ := congrArg (ν A + ·) (measure_congr he).symm
    _ = ν univ := measure_add_measure_compl₀ hs
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hr
  have ht : ν A = P {w | w ∈ E ∧ 0 < f w} := by
    change P.restrict E A = _
    rw [Measure.restrict_apply₀' hE]
    exact congrArg (fun S : Set Ω => P S) (Set.ext fun w => and_comm)
  have ha : ν B = P {w | w ∈ E ∧ f w = 0} := by
    change P.restrict E B = _
    rw [Measure.restrict_apply₀' hE]
    exact congrArg (fun S : Set Ω => P S) (Set.ext fun w => and_comm)
  rw [ht, ha, show ν univ = P E from Measure.restrict_apply_univ E] at hr
  field_simp [ne_of_gt hp]
  linarith
