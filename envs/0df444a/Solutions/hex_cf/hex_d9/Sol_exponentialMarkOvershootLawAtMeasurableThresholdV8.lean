-- Prove2me | solution 1 for exponentialMarkOvershootLawAtMeasurableThresholdV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:08:41.567081+00:00
-- url     : https://prove2.me/submissions/dae4826d-10dc-4619-9add-de266f9736e6

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem exponentialMarkOvershootAtMeasurableThresholdV8
    {A : Type} [MeasurableSpace A]
    (μ : Measure A) (ν : Measure NNReal) [IsProbabilityMeasure ν]
    (rate : ℝ) (hExp : ∀ r : NNReal, ν (Ioi r) = ENNReal.ofReal (Real.exp (-rate*(r:ℝ))))
    (r : A → NNReal) (hr : Measurable r)
    (S : Set A) (hS : MeasurableSet S) (u : NNReal) :
    (μ.prod ν) {z : A × NNReal | z.1 ∈ S ∧ r z.1 + u < z.2} =
    (μ.prod ν) {z : A × NNReal | z.1 ∈ S ∧ r z.1 < z.2} *
      ENNReal.ofReal (Real.exp (-rate*(u:ℝ))) := by
  let F (y : NNReal) : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 + y < z.2}
  have hF (y : NNReal) : MeasurableSet (F y) :=
    (measurable_fst hS).inter (measurableSet_lt (α := NNReal) ((hr.comp measurable_fst).add_const y) measurable_snd)
  have hZ : F 0 = {z : A × NNReal | z.1 ∈ S ∧ r z.1 < z.2} := by
    ext z
    simp [F]
  change (μ.prod ν) (F u) = _
  rw [← hZ,Measure.prod_apply (hF u),Measure.prod_apply (hF 0)]
  let c := ENNReal.ofReal (Real.exp (-rate*(u:ℝ)))
  have he (a : A) : ν (Prod.mk a ⁻¹' F u) = ν (Prod.mk a ⁻¹' F 0) * c := by
    by_cases ha : a ∈ S
    · have hs (v : NNReal) : Prod.mk a ⁻¹' F v = Ioi (r a+v) := by
        ext x
        simp [F,ha]
      rw [hs u,hs 0,add_zero,hExp,hExp]
      have hh : -rate * ((r a+u : NNReal) : ℝ) = -rate*(r a:ℝ) + -rate*(u:ℝ) := by
        rw [NNReal.coe_add,mul_add]
      rw [hh,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · have hs (v : NNReal) : Prod.mk a ⁻¹' F v = ∅ := by
        ext x
        simp [F,ha]
      rw [hs u,hs 0,measure_empty,zero_mul]
  simp_rw [he]
  apply lintegral_mul_const''
  exact (measurable_measure_prodMk_left (ν := ν) (hF 0)).aemeasurable

theorem solution
    {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure NNReal) [IsProbabilityMeasure ν]
    (rate : ℝ) (hExp : ∀ r : NNReal, ν (Ioi r) = ENNReal.ofReal (Real.exp (-rate*(r:ℝ))))
    (r : A → NNReal) (hr : Measurable r)
    (S : Set A) (hS : MeasurableSet S) :
    let crossed : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
    Measure.map (fun z : A × NNReal => z.2-r z.1) ((μ.prod ν).restrict crossed) =
      ((μ.prod ν) crossed) • ν := by
  dsimp only
  let crossed : Set (A × NNReal) := {z | z.1 ∈ S ∧ r z.1 < z.2}
  let residual (z : A × NNReal) : NNReal := z.2-r z.1
  let M := Measure.map residual ((μ.prod ν).restrict crossed)
  let N := ((μ.prod ν) crossed) • ν
  change M = N
  have hf : Measurable residual :=
    (show Measurable (Prod.snd : A × NNReal → NNReal) from measurable_snd).sub (hr.comp measurable_fst)
  have hc : MeasurableSet crossed := (measurable_fst hS).inter
    (measurableSet_lt (α := NNReal) (hr.comp measurable_fst) measurable_snd)
  have hM : M univ = (μ.prod ν) crossed := by
    rw [show M = Measure.map residual ((μ.prod ν).restrict crossed) from rfl,
      Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]
  have hN : N univ = (μ.prod ν) crossed := by
    simp only [N,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  have hTail (u : NNReal) : M (Ioi u) = N (Ioi u) := by
    have hpre : residual ⁻¹' Ioi u ∩ crossed =
      {z : A × NNReal | z.1 ∈ S ∧ r z.1 + u < z.2} := by
      ext z
      change (u < z.2-r z.1 ∧ z.1 ∈ S ∧ r z.1 < z.2) ↔ _
      rw [lt_tsub_iff_right,add_comm u]
      constructor
      · rintro ⟨hp,hS',_⟩
        exact ⟨hS',hp⟩
      · rintro ⟨hS',hp⟩
        exact ⟨hp,hS',le_self_add.trans_lt hp⟩
    rw [show M = Measure.map residual ((μ.prod ν).restrict crossed) from rfl,
      Measure.map_apply hf measurableSet_Ioi,Measure.restrict_apply (hf measurableSet_Ioi),hpre]
    have ht := exponentialMarkOvershootAtMeasurableThresholdV8 μ ν rate hExp r hr S hS u
    exact ht.trans (by simp only [N,crossed,Measure.smul_apply,smul_eq_mul,hExp])
  letI : IsFiniteMeasure M := ⟨hM ▸ measure_lt_top (μ.prod ν) crossed⟩
  letI : IsFiniteMeasure N := ⟨hN ▸ measure_lt_top (μ.prod ν) crossed⟩
  apply Measure.ext_of_Iic
  intro u
  rw [← Set.compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top M _),
    measure_compl measurableSet_Ioi (measure_ne_top N _),hM,hN,hTail]

