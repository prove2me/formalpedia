-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.genuineSubordinatorIndependentLifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:31:33.633328+00:00
-- url     : https://prove2.me/submissions/6a5dccb1-f97c-4ade-b1d0-ce0d0713936a

import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.FiniteDimensionalLaws
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A genuine path measure with stationary independent coordinate increments
can be paired with an independent lifetime without changing its process law. -/
theorem solution (Q : Measure (NNReal → NNReal × NNReal)) [IsProbabilityMeasure Q]
    (V : Measure NNReal) [IsProbabilityMeasure V]
    (hs : ∀ s t : NNReal, Q.map (fun z => z (s+t) - z s) = Q.map (fun z => z t))
    (hi : ∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
      Q {z | ∀ i : Fin k, z (times i.succ) - z (times i.castSucc) ∈ A i} =
        ∏ i : Fin k, Q {z | z (times i.succ) - z (times i.castSucc) ∈ A i}) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    ∀ R : Measure Path, IsProbabilityMeasure R → R.map Subtype.val = Q →
      ∃ W : Measure (Path × NNReal), IsProbabilityMeasure W ∧
        IsBivariateSubordinator W (fun t z => z.1.1 t) ∧
        W.map (fun z => (z.1.1,z.2)) = Q.prod V ∧
        ∀ (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set (NNReal × NNReal))
          (B : Set NNReal), (∀ i, MeasurableSet (A i)) → MeasurableSet B →
          W {z | z.2 ∈ B ∧ ∀ i, z.1.1 (times i) ∈ A i} =
            W {z | z.2 ∈ B} * W {z | ∀ i, z.1.1 (times i) ∈ A i} := by
  classical
  dsimp only
  intro R hR hmap
  letI := hR
  let W := R.prod V
  let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
  let C (z : Path × NNReal) : NNReal → NNReal × NNReal := z.1.1
  have hC : Measurable C := measurable_subtype_coe.comp measurable_fst
  have hCQ : W.map C = Q := by
    change (R.prod V).map (Subtype.val ∘ Prod.fst) = Q
    rw [← Measure.map_map measurable_subtype_coe measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,hmap]
  have hW : W.map (fun z => (z.1.1,z.2)) = Q.prod V := by
    change (R.prod V).map (Prod.map Subtype.val (id : NNReal → NNReal)) = _
    rw [← Measure.map_prod_map R V measurable_subtype_coe measurable_id,Measure.map_id,hmap]
  have htransfer (D : Set (NNReal → NNReal × NNReal)) (hD : MeasurableSet D) :
      W (C ⁻¹' D) = Q D := by rw [← Measure.map_apply hC hD,hCQ]
  refine ⟨W,inferInstance,?_,hW,?_⟩
  refine ⟨fun t => (measurable_pi_apply t).comp hC,?_,?_,?_,?_,?_⟩
  · exact ae_of_all _ fun z => z.1.2.1
  · exact ae_of_all _ fun z => ⟨z.1.2.2.1,z.1.2.2.2.1⟩
  · intro s t
    let f (z : NNReal → NNReal × NNReal) := z (s+t) - z s
    have hf : Measurable f := ((measurable_pi_apply (s+t)).fst.sub (measurable_pi_apply s).fst).prodMk
      ((measurable_pi_apply (s+t)).snd.sub (measurable_pi_apply s).snd)
    change W.map (f ∘ C) = W.map ((fun z => z t) ∘ C)
    rw [← Measure.map_map hf hC,← Measure.map_map (measurable_pi_apply t) hC,hCQ]
    exact hs s t
  · intro k times ht A hA
    let D (i : Fin k) : Set (NNReal → NNReal × NNReal) :=
      {z | z (times i.succ) - z (times i.castSucc) ∈ A i}
    have hm (i : Fin k) : MeasurableSet (D i) :=
      (((measurable_pi_apply (times i.succ)).fst.sub (measurable_pi_apply (times i.castSucc)).fst).prodMk
        ((measurable_pi_apply (times i.succ)).snd.sub (measurable_pi_apply (times i.castSucc)).snd)) (hA i)
    have hJ : MeasurableSet {z | ∀ i, z ∈ D i} := by
      rw [show {z | ∀ i, z ∈ D i} = ⋂ i, D i from by ext z; simp]
      exact MeasurableSet.iInter hm
    change W (C ⁻¹' {z | ∀ i, z ∈ D i}) = ∏ i, W (C ⁻¹' D i)
    rw [htransfer _ hJ]
    simp_rw [htransfer _ (hm _)]
    exact hi k times ht A hA
  · exact ae_of_all _ fun z => z.1.2.2.2.2
  · intro k times A B hA hB
    let D : Set (NNReal → NNReal × NNReal) := {z | ∀ i, z (times i) ∈ A i}
    have hm : MeasurableSet D := by
      rw [show D = ⋂ i, (fun (z : NNReal → NNReal × NNReal) => z (times i)) ⁻¹' A i from by ext z; simp [D]]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply (times i)) (hA i)
    let E : Set Path := Subtype.val ⁻¹' D
    have h1 : {z : Path × NNReal | z.2 ∈ B ∧ ∀ i, z.1.1 (times i) ∈ A i} = E ×ˢ B := by
      ext z; simp [E,D,and_comm]
    have h2 : {z : Path × NNReal | z.2 ∈ B} = univ ×ˢ B := by ext z; simp
    have h3 : {z : Path × NNReal | ∀ i, z.1.1 (times i) ∈ A i} = E ×ˢ univ := by
      ext z; simp [E,D]
    rw [h1,h2,h3]
    rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,one_mul,mul_one,mul_comm]
