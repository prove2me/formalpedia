-- Prove2me | solution 1 for commonJointRestartLawOnMarkedCrossingsV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:36:10.493527+00:00
-- url     : https://prove2.me/submissions/a4c9328e-2147-4601-9664-dd79a6272e06

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Process.Basic
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem restartPathAndUnusedMarksUnderIndependentSelectionV8
    {Ω A B C Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Ω → A) (unused : Ω → B) (path : Ω → C) (restart : C → Y)
    (hPast : Measurable past) (hUnused : Measurable unused) (hPath : Measurable path)
    (hRestart : Measurable restart)
    (hM : IndepFun past unused P)
    (hX : IndepFun (fun w => (past w,unused w)) path P)
    (S : Set A) (hS : MeasurableSet S) (T : Set C) (hT : MeasurableSet T)
    (μ : Measure Y)
    (hLaw : Measure.map (restart ∘ path) (P.restrict (path ⁻¹' T)) =
      (P (path ⁻¹' T)) • μ) :
    let alive : Set Ω := past ⁻¹' S ∩ path ⁻¹' T
    Measure.map (fun w => (restart (path w),unused w)) (P.restrict alive) =
      (P alive) • (μ.prod (Measure.map unused P)) := by
  dsimp only
  let alive : Set Ω := past ⁻¹' S ∩ path ⁻¹' T
  let p (w : Ω) := (past w,unused w)
  let q (w : Ω) := (restart (path w),unused w)
  have hq : Measurable q := (hRestart.comp hPath).prodMk hUnused
  letI : IsProbabilityMeasure (Measure.map unused P) :=
    Measure.isProbabilityMeasure_map hUnused.aemeasurable
  have halive : P alive = P (past ⁻¹' S) * P (path ⁻¹' T) := by
    exact (hX.comp measurable_fst measurable_id).measure_inter_preimage_eq_mul S T hS hT
  change Measure.map q (P.restrict alive) = (P alive) • μ.prod (Measure.map unused P)
  apply Measure.ext_prod
  intro U V hU hV
  rw [Measure.map_apply hq (hU.prod hV),Measure.restrict_apply (hq (hU.prod hV)),
    Measure.smul_apply,smul_eq_mul,Measure.prod_prod,Measure.map_apply hUnused hV]
  have he : q ⁻¹' (U ×ˢ V) ∩ alive = p ⁻¹' (S ×ˢ V) ∩ path ⁻¹' (restart ⁻¹' U ∩ T) := by
    ext w
    change (restart (path w) ∈ U ∧ unused w ∈ V) ∧ (past w ∈ S ∧ path w ∈ T) ↔
      (past w ∈ S ∧ unused w ∈ V) ∧ (restart (path w) ∈ U ∧ path w ∈ T)
    tauto
  have hE : P (path ⁻¹' (restart ⁻¹' U ∩ T)) = (P (path ⁻¹' T)) * μ U := by
    have h := congrArg (fun m : Measure Y => m U) hLaw
    change Measure.map (restart ∘ path) (P.restrict (path ⁻¹' T)) U = ((P (path ⁻¹' T)) • μ) U at h
    rw [Measure.map_apply (hRestart.comp hPath) hU,
      Measure.restrict_apply ((hRestart.comp hPath) hU),Measure.smul_apply,smul_eq_mul] at h
    exact h
  rw [he,hX.measure_inter_preimage_eq_mul (S ×ˢ V) (restart ⁻¹' U ∩ T) (hS.prod hV)
      ((hRestart hU).inter hT),hE,halive]
  change P (past ⁻¹' S ∩ unused ⁻¹' V) * (P (path ⁻¹' T) * μ U) =
    (P (past ⁻¹' S) * P (path ⁻¹' T)) * (μ U * P (unused ⁻¹' V))
  rw [hM.measure_inter_preimage_eq_mul S V hS hV]
  ac_rfl


private theorem commonRestartLawOnCountableCrossingPartitionV8
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) (ν : Measure Y)
    (D : Nat → Set Ω) (hD : ∀ n, MeasurableSet (D n))
    (hDisj : Pairwise (fun n m => Disjoint (D n) (D m)))
    (restart : Ω → Y) (hRestart : Measurable restart)
    (stage : Nat → Ω → Y) (hStage : ∀ n, Measurable (stage n))
    (hEq : ∀ n w, w ∈ D n → restart w = stage n w)
    (hLaw : ∀ n, Measure.map (stage n) (P.restrict (D n)) = (P (D n)) • ν) :
    Measure.map restart (P.restrict (⋃ n, D n)) = (P (⋃ n, D n)) • ν := by
  ext T hT
  have hp : MeasurableSet (restart ⁻¹' T) := hRestart hT
  rw [Measure.map_apply hRestart hT, Measure.restrict_apply hp,Measure.smul_apply,smul_eq_mul,
    Set.inter_iUnion]
  have hDj : Pairwise fun n m => Disjoint (restart ⁻¹' T ∩ D n) (restart ⁻¹' T ∩ D m) := by
    intro n m hnm
    exact (hDisj hnm).mono Set.inter_subset_right Set.inter_subset_right
  rw [measure_iUnion hDj (fun n => hp.inter (hD n)),measure_iUnion hDisj hD,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro n
  have hEval := congrArg (fun m : Measure Y => m T) (hLaw n)
  change (Measure.map (stage n) (P.restrict (D n))) T = ((P (D n)) • ν) T at hEval
  rw [Measure.map_apply (hStage n) hT,Measure.restrict_apply (hStage n hT),
    Measure.smul_apply,smul_eq_mul] at hEval
  convert hEval using 2
  ext w
  constructor <;> rintro ⟨hw,hd⟩
  · change restart w ∈ T at hw
    refine ⟨?_,hd⟩
    change stage n w ∈ T
    rwa [← hEq n w hd]
  · change stage n w ∈ T at hw
    refine ⟨?_,hd⟩
    change restart w ∈ T
    rwa [hEq n w hd]

theorem solution
    {Ω A B C Y : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (past : Nat → Ω → A) (unused : Nat → Ω → B) (path : Ω → C) (shift : Nat → C → Y)
    (hPast : ∀ n, Measurable (past n)) (hUnused : ∀ n, Measurable (unused n)) (hPath : Measurable path)
    (hShift : ∀ n, Measurable (shift n))
    (hM : ∀ n, IndepFun (past n) (unused n) P)
    (hX : ∀ n, IndepFun (fun w => (past n w,unused n w)) path P)
    (S : Nat → Set A) (hS : ∀ n, MeasurableSet (S n))
    (T : Nat → Set C) (hT : ∀ n, MeasurableSet (T n))
    (μ : Measure Y) (ν : Measure B)
    (hν : ∀ n, Measure.map (unused n) P = ν)
    (hShiftLaw : ∀ n, Measure.map (shift n ∘ path) (P.restrict (path ⁻¹' T n)) =
      (P (path ⁻¹' T n)) • μ)
    (hDisj : Pairwise (fun n m => Disjoint
      ((past n) ⁻¹' S n ∩ path ⁻¹' T n) ((past m) ⁻¹' S m ∩ path ⁻¹' T m)))
    (restart : Ω → Y × B) (hRestart : Measurable restart)
    (hEq : ∀ n w, past n w ∈ S n → path w ∈ T n →
      restart w = (shift n (path w),unused n w)) :
    let C' (n : Nat) := (past n) ⁻¹' S n ∩ path ⁻¹' T n
    Measure.map restart (P.restrict (⋃ n, C' n)) = (P (⋃ n, C' n)) • (μ.prod ν) := by
  dsimp only
  let D (n : Nat) := (past n) ⁻¹' S n ∩ path ⁻¹' T n
  let stage (n : Nat) (w : Ω) := (shift n (path w),unused n w)
  have hD (n : Nat) : MeasurableSet (D n) := (hPast n (hS n)).inter (hPath (hT n))
  have hStage (n : Nat) : Measurable (stage n) := ((hShift n).comp hPath).prodMk (hUnused n)
  have hLaw (n : Nat) : Measure.map (stage n) (P.restrict (D n)) = (P (D n)) • (μ.prod ν) := by
    have h := restartPathAndUnusedMarksUnderIndependentSelectionV8 P (past n) (unused n) path (shift n)
      (hPast n) (hUnused n) hPath (hShift n) (hM n) (hX n) (S n) (hS n) (T n) (hT n) μ (hShiftLaw n)
    rw [hν n] at h
    exact h
  exact commonRestartLawOnCountableCrossingPartitionV8 P (μ.prod ν) D hD hDisj
    restart hRestart stage hStage (fun n w hw => hEq n w hw.1 hw.2) hLaw

