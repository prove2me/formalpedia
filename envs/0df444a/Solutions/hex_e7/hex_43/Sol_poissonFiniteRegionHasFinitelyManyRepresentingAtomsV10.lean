-- Prove2me | solution 1 for poissonFiniteRegionHasFinitelyManyRepresentingAtomsV10
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:40:14.003764+00:00
-- url     : https://prove2.me/submissions/acc8da00-ecb8-4365-9668-6f734edc7a5e

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Count
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem atomicMeasureMeasurableCountEncardV10
    {E : Type} [MeasurableSpace E] (A S : Set E) (hS : MeasurableSet S)
    :
    (Measure.sum (fun a : A => Measure.dirac a.val)) S = ((A ∩ S).encard : ENNReal) := by
  classical
  rw [Measure.sum_apply _ hS]
  have hD (a : A) : Measure.dirac a.val S =
      {a : A | a.val ∈ S}.indicator (fun _ => (1 : ENNReal)) a := by
    rw [Measure.dirac_apply' _ hS]
    by_cases hk : a.val ∈ S <;> simp [hk]
  simp_rw [hD]
  rw [← tsum_subtype]
  let e : {a : A // a.val ∈ S} ≃ ↑(A ∩ S) := {
    toFun a := ⟨a.val.val,a.val.property,a.property⟩
    invFun a := ⟨⟨a.val,a.property.1⟩,a.property.2⟩
    left_inv a := rfl
    right_inv a := rfl }
  calc
    (∑' (_ : {a : A // a.val ∈ S}), (1 : ENNReal)) =
        ∑' (_ : ↑(A ∩ S)), (1 : ENNReal) := e.tsum_eq (fun _ : ↑(A ∩ S) => (1 : ENNReal))
    _ = _ := ENNReal.tsum_set_one _

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (N : Ω → Measure E) (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (U : Set E) (hU : MeasurableSet U) (hfin : m U ≠ ⊤) :
    ∀ᵐ w ∂P, ∀ A : Set E, N w = Measure.sum (fun a : A => Measure.dirac a.val) → (A ∩ U).Finite := by
  filter_upwards [hN.1.2.1 U hU (lt_top_iff_ne_top.mpr hfin)] with w hw
  obtain ⟨k,hk⟩ := hw
  intro A hA
  by_contra hinf
  have he := atomicMeasureMeasurableCountEncardV10 A U hU
  rw [← hA,hk,Set.encard_eq_top hinf,ENat.toENNReal_top] at he
  exact ENNReal.natCast_ne_top k he
