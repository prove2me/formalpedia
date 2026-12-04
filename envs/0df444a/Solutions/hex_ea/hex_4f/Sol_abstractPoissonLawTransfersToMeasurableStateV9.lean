-- Prove2me | solution 1 for abstractPoissonLawTransfersToMeasurableStateV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:08:01.093439+00:00
-- url     : https://prove2.me/submissions/9b9a1552-5124-48ee-88f1-36e41cdeac32

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω W E : Type} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : Measure E)
    (state : Ω → W) (hs : Measurable state)
    (N : W → Measure E) (hN : Measurable N)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 P m (N ∘ state))
    (Q : Measure W) [IsProbabilityMeasure Q] (hQ : Q = Measure.map state P) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02 Q m N := by
  have hEval (A : Set E) (hA : MeasurableSet A) : Measurable (fun w => N w A) :=
    (Measure.measurable_coe hA).comp hN
  have hTest (S : Set W) (hS : MeasurableSet S) :
      Q S = P (state ⁻¹' S) := by rw [hQ,Measure.map_apply hs hS]
  refine ⟨hEval,?_,?_,?_,?_⟩
  · intro A hA hm
    have he : MeasurableSet {w : W | ∃ k : Nat, N w A = ↑k} := by
      rw [show {w : W | ∃ k : Nat, N w A = ↑k} = ⋃ k : Nat, {w : W | N w A = ↑k} by
        ext w; simp]
      exact MeasurableSet.iUnion (fun k => measurableSet_eq_fun (hEval A hA) measurable_const)
    rw [ae_iff]
    exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.2.1 A hA hm))
  · intro A hA hm
    rw [hQ,Measure.map_map (hEval A hA) hs]
    exact hPRM.2.2.1 A hA hm
  · intro A hA hm
    have he : MeasurableSet {w : W | N w A = ⊤} :=
      measurableSet_eq_fun (hEval A hA) measurable_const
    rw [ae_iff]
    exact (hTest _ he.compl).trans (ae_iff.mp (hPRM.2.2.2.1 A hA hm))
  · intro ι hι A hA hd
    let e (i : ι) (x : W) := N x (A i)
    have hme (i : ι) : Measurable (e i) := hEval (A i) (hA i)
    have hi := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hPRM.2.2.2.2 A hA hd)
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro I sets hsets
    let S := ⋂ i ∈ I, (e i) ⁻¹' sets i
    have hS : MeasurableSet S := by
      change MeasurableSet (⋂ i ∈ I, (e i) ⁻¹' sets i)
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun hi => hme i (hsets i hi)))
    have hR : state ⁻¹' S = ⋂ i ∈ I, (fun z => (N ∘ state) z (A i)) ⁻¹' sets i := by
      ext a
      simp [S,e]
    change Q S = ∏ i ∈ I, Q ((e i) ⁻¹' sets i)
    rw [hTest S hS,hR,hi I hsets]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hTest ((e i) ⁻¹' sets i) (hme i (hsets i hi))).symm

