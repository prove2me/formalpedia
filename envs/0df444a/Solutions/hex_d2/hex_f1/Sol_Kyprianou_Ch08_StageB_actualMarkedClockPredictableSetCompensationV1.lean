-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualMarkedClockPredictableSetCompensationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:53:23.717913+00:00
-- url     : https://prove2.me/submissions/5070a4ec-4e91-49e7-9cb2-722411c7844d

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_41.hex_c9.Thm_Kyprianou_Ch08_StageB_actualMarkedClockSectionMeasurableV1
import Theorems.hex_d2.hex_5f.Thm_Kyprianou_Ch08_StageB_actualFiniteHorizonMarkedCompensationAmbientV1
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    [SFinite X.ν] (E : Set ((ℝ≥0 × Ω) × ℝ))
    (hE : MeasurableSet[F.rightCont.predictable.prod inferInstance] E) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
      (fun t => (t, Z t w))
    (∫⁻ w, N w {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E} ∂P) =
      ∫⁻ t, ∫⁻ w, X.ν {z : ℝ | ((t,w),z) ∈ E} ∂P ∂positiveTimeLebesgue := by
  classical
  intro Z N
  have hbase := AvramDividend.Classical.avram_p3_b_bvjump_original_predictable_le_product_space F
  have hLE : F.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace ((ℝ≥0 × Ω) × ℝ)) := by
    change F.rightCont.predictable.comap Prod.fst ⊔ (inferInstance : MeasurableSpace ℝ).comap Prod.snd ≤ _
    exact sup_le_sup (MeasurableSpace.comap_mono hbase) le_rfl
  have hEm : MeasurableSet E := hLE _ hE
  let S := fun w => {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}
  have hS (w : Ω) : MeasurableSet (S w) :=
    hEm.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  let K := fun (n : ℕ) (w : Ω) => S w ∩ (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ))
  have hKm (n : ℕ) (w : Ω) : MeasurableSet (K n w) :=
    (hS w).inter (measurableSet_Iic.prod MeasurableSet.univ)
  have hKm' (n : ℕ) : Measurable (fun w => N w (K n w)) := by
    let E' := E ∩ {p : (ℝ≥0 × Ω) × ℝ | p.1.1 ≤ (n : ℝ≥0)}
    have hE' : MeasurableSet E' :=
      hEm.inter (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
    have h := actualMarkedClockSectionMeasurableV1 X E' hE'
    have heq (w : Ω) : K n w = {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E'} := by
      ext p
      simp [K,E',S]
    simpa only [heq] using h
  have hKUp (w : Ω) : Monotone (fun n => K n w) := by
    intro a b hab p hp
    exact ⟨hp.1,Iic_subset_Iic.mpr (Nat.cast_le.mpr hab) hp.2.1,hp.2.2⟩
  have hKUnion (w : Ω) : (⋃ n, K n w) = S w := by
    apply (iUnion_subset fun n => inter_subset_left).antisymm
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact mem_iUnion.mpr ⟨n,hp,hn,trivial⟩
  have hFin (n : ℕ) :
      (∫⁻ w, N w (K n w) ∂P) =
        ∫⁻ t in Iic (n : ℝ≥0), ∫⁻ w, X.ν {z : ℝ | ((t,w),z) ∈ E} ∂P ∂positiveTimeLebesgue := by
    let g : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
    have hg : Measurable[F.rightCont.predictable.prod inferInstance] g := measurable_const.indicator hE
    have he := actualFiniteHorizonMarkedCompensationAmbientV1 X (n : ℝ≥0) g hg
    change (∫⁻ w, N w (K n w) ∂P) = _
    refine Eq.trans ?_ (he.trans ?_)
    · apply lintegral_congr
      intro w
      change N w (K n w) =
        ∫⁻ p in Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ), (S w).indicator (1 : (ℝ≥0 × ℝ) → ℝ≥0∞) p ∂N w
      simpa only [K, Measure.restrict_apply (hS w)] using
        (lintegral_indicator_one (μ := (N w).restrict (Iic (n : ℝ≥0) ×ˢ (univ : Set ℝ))) (hS w)).symm
    · apply setLIntegral_congr_fun measurableSet_Iic
      intro t _
      apply lintegral_congr
      intro w
      change (∫⁻ z, ({z | ((t,w),z) ∈ E} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) z ∂X.ν) = _
      exact lintegral_indicator_one (hEm.preimage (measurable_const.prodMk measurable_id))
  have hAll (w : Ω) : N w (S w) = ⨆ n, N w (K n w) := by
    rw [← hKUnion w, (hKUp w).directed_le.measure_iUnion]
  change (∫⁻ w, N w (S w) ∂P) = _
  rw [lintegral_congr hAll, lintegral_iSup hKm' (fun a b hab w => measure_mono (hKUp w hab))]
  simp_rw [hFin]
  let B := fun n : ℕ => Iic (n : ℝ≥0)
  have hB : (⋃ n, B n) = univ := by
    ext t
    simp only [B,mem_iUnion,mem_Iic,mem_univ, iff_true]
    exact exists_nat_ge t
  have hBmono : Monotone B := fun a b hab => Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
  rw [← setLIntegral_iUnion_of_directed _ hBmono.directed_le, hB, Measure.restrict_univ]
