-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.rawGreedyMeshFunctional
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:03:30.541234+00:00
-- url     : https://prove2.me/submissions/d8097c62-7c5d-46b8-b41a-0c7a4d8a53c2

import Mathlib
import Theorems.hex_d3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_strictContactInfimumFromWeakRationalInfima
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega Z : Type} [MeasurableSpace Omega] [MeasurableSpace Z]
    (P : Measure Omega) (p : Omega → Z)
    (C : Omega → Set NNReal) (G : ℚ≥0 → Z → WithTop NNReal)
    (hG : ∀ q, Measurable (G q))
    (hEq : ∀ᵐ w ∂P, ∀ q : ℚ≥0, G q (p w) =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | (q : NNReal) ≤ r ∧ r ∈ C w}))
    (d : NNReal) :
    let H : Nat → Z → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ prev z => ⨅ q : ℚ≥0, if prev z + (d : WithTop NNReal) < ((q : NNReal) : WithTop NNReal)
        then G q z else ⊤)
    let T : Nat → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
      (fun _ prev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
        {r | prev w + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C w}))
    (∀ i, Measurable (H i)) ∧ (∀ᵐ w ∂P, ∀ i, H i (p w) = T i w) := by
  classical
  dsimp only
  let H : Nat → Z → WithTop NNReal := Nat.rec (fun _ => 0)
    (fun _ prev z => ⨅ q : ℚ≥0, if prev z + (d : WithTop NNReal) < ((q : NNReal) : WithTop NNReal)
      then G q z else ⊤)
  let T : Nat → Omega → WithTop NNReal := Nat.rec (fun _ => 0)
    (fun _ prev w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | prev w + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C w}))
  constructor
  · change ∀ i, Measurable (H i)
    intro i
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      change Measurable (fun z => ⨅ q : ℚ≥0, if H i z + (d : WithTop NNReal) < ((q : NNReal) : WithTop NNReal)
        then G q z else ⊤)
      apply Measurable.iInf
      intro q
      have hm : Monotone (fun v : WithTop NNReal => v + (d : WithTop NNReal)) :=
        fun a b hab => add_le_add_left hab _
      exact Measurable.ite (measurableSet_lt (hm.measurable.comp ih) measurable_const) (hG q) measurable_const
  · filter_upwards [hEq] with w hw
    change ∀ i, H i (p w) = T i w
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change (⨅ q : ℚ≥0, if H i (p w) + (d : WithTop NNReal) < ((q : NNReal) : WithTop NNReal)
        then G q (p w) else ⊤) =
        sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
          {r | T i w + (d : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ C w})
      simp only [ih,hw]
      exact (Kyprianou.Ch06.WorkerC1.strictContactInfimumFromWeakRationalInfima (C w) (T i w + (d : WithTop NNReal))).symm
