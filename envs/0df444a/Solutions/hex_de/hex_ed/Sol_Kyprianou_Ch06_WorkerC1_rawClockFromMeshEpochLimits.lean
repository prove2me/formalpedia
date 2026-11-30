-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.rawClockFromMeshEpochLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:15:02.846702+00:00
-- url     : https://prove2.me/submissions/aba9c4a9-539d-4a45-ba8e-9a4b536ea95d

import Mathlib
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    {Z : Type} [MeasurableSpace Z]
    (H : Nat → Nat → Z → WithTop NNReal)
    (hH : ∀ n i, Measurable (H n i)) (c : Nat → NNReal) :
    ∃ G : Z → NNReal → NNReal,
      (∀ t, Measurable (fun z => G z t)) ∧
      ∀ (z : Z) (t : NNReal) (N : Nat → Nat) (l : NNReal),
        (∀ n i, H n i z ≤ (t : WithTop NNReal) ↔ i < N n) →
        Tendsto (fun n => c n * (N n : NNReal)) atTop (nhds l) →
        G z t = l := by
  classical
  let A (n : Nat) (t : NNReal) (z : Z) : ENNReal :=
    ⨆ i : Nat, if H n i z ≤ (t : WithTop NNReal) then ((i+1 : Nat) : ENNReal) else 0
  let B (n : Nat) (t : NNReal) (z : Z) : ENNReal := (c n : ENNReal) * A n t z
  let G (z : Z) (t : NNReal) : NNReal := (limsup (fun n => B n t z) atTop).toNNReal
  have hA (n : Nat) (t : NNReal) : Measurable (A n t) := by
    apply Measurable.iSup
    intro i
    exact Measurable.ite (measurableSet_le (hH n i) measurable_const) measurable_const measurable_const
  refine ⟨G,fun t => ENNReal.measurable_toNNReal.comp (Measurable.limsup
    (fun n => measurable_const.mul (hA n t))),?_⟩
  intro z t N l hp hlim
  have hEq (n : Nat) : A n t z = (N n : ENNReal) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      split_ifs with hi
      · exact_mod_cast Nat.succ_le_of_lt ((hp n i).mp hi)
      · exact zero_le
    · by_cases hn : N n = 0
      · simp [hn]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have hi : H n k z ≤ (t : WithTop NNReal) := (hp n k).mpr (by rw [hk]; exact Nat.lt_succ_self k)
        have hh := le_iSup (fun i : Nat => if H n i z ≤ (t : WithTop NNReal) then ((i+1 : Nat) : ENNReal) else 0) k
        rw [if_pos hi] at hh
        simpa [hk,A] using hh
  have hB (n : Nat) : B n t z = ((c n * (N n : NNReal) : NNReal) : ENNReal) := by
    simp [B,hEq]
  have ht : Tendsto (fun n => B n t z) atTop (nhds (l : ENNReal)) := by
    simp only [hB]
    exact ENNReal.continuous_coe.continuousAt.tendsto.comp hlim
  change (limsup (fun n => B n t z) atTop).toNNReal = l
  rw [ht.limsup_eq,ENNReal.toNNReal_coe]
