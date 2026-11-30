-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.rawFiltrationContactObservationGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:14:32.464587+00:00
-- url     : https://prove2.me/submissions/1bc83519-9d0c-49a9-9db8-8818713ef42b

import Theorems.hex_b2.hex_7f.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactDetector
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_e3.hex_43.Thm_Kyprianou_Ch06_WorkerC_countableObservationPositiveSections
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable deterministic observation grid for positive occupation, with
adapted contact events in the original filtration and exact contacts a.s. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure NNReal) [SFinite mu] [NullSingletonClass mu]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (J : Nat → Set NNReal) (hJ : ∀ n, MeasurableSet (J n)) :
    ∃ (C : Set (NNReal × Omega)) (D : Set NNReal),
      MeasurableSet C ∧ D.Countable ∧
      (∀ t, @MeasurableSet Omega (F t) {w | (t,w) ∈ C}) ∧
      ∀ᵐ w ∂P, (∀ t ∈ D, (t,w) ∈ C ↔ t ∈ MaximumContactTimes X w) ∧
        ∀ n, 0 < mu (MaximumContactTimes X w ∩ J n) →
          ∃ t ∈ D, t ∈ J n ∧ (t,w) ∈ C := by
  classical
  obtain ⟨C,hC,hAdapt,hdet⟩ :=
    Kyprianou.Ch06.WorkerC.clockLeftContactDetector F hL.1 X L hL.2.1
  obtain ⟨K,hK,hKE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  let B := (C \ K) ∪ (K \ C)
  have hB : MeasurableSet B := (hC.diff hK).union (hK.diff hC)
  have hpath : ∀ᵐ w ∂P, ∀ᵐ t ∂mu, (t,w) ∉ B := by
    filter_upwards [hKE,hX.2.2.2.2,hL.2.2.1] with w hw hx hl
    have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
      have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with he | he
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact he) t
      obtain ⟨b,hb⟩ := hh
      exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    have hc := hdet w (fun t => (hx t).1) hb hl.1 hl.2.2.2
    apply ae_iff.mpr
    simp only [not_not]
    apply measure_mono_null _ (hc.measure_zero mu)
    intro t ht
    rcases ht with h | h
    · exact Or.inl ⟨h.1,fun he => h.2 ((hw t).mpr he)⟩
    · exact Or.inr ⟨(hw t).mp h.1,h.2⟩
  have hflip : ∀ᵐ t ∂mu, ∀ᵐ w ∂P, (t,w) ∉ B :=
    (Measure.ae_ae_comm hB.compl).mpr hpath
  let G := {t | ∀ᵐ w ∂P, (t,w) ∉ B}
  obtain ⟨D,hDc,hDG,hD⟩ :=
    Kyprianou.Ch06.WorkerC.countableObservationPositiveSections mu P C hC G hflip J hJ
  letI : Countable D := hDc.to_subtype
  have hExact : ∀ᵐ w ∂P, ∀ t : D, (t.val,w) ∈ C ↔ (t.val,w) ∈ K := by
    apply ae_all_iff.mpr
    intro t
    filter_upwards [hDG t.property] with w hw
    constructor
    · intro h
      by_contra hn
      exact hw (Or.inl ⟨h,hn⟩)
    · intro h
      by_contra hn
      exact hw (Or.inr ⟨h,hn⟩)
  refine ⟨C,D,hC,hDc,hAdapt,?_⟩
  filter_upwards [hKE,hExact,hD,hpath] with w hw he hd hp
  constructor
  · intro t ht
    exact (he ⟨t,ht⟩).trans (hw t)
  · intro n hn
    have hEq : ({t | (t,w) ∈ C} ∩ J n : Set NNReal) =ᵐ[mu] (MaximumContactTimes X w ∩ J n : Set NNReal) := by
      filter_upwards [hp] with t ht
      apply propext
      have h : (t,w) ∈ C ↔ (t,w) ∈ K := by
        constructor
        · intro hc
          by_contra hk
          exact ht (Or.inl ⟨hc,hk⟩)
        · intro hk
          by_contra hc
          exact ht (Or.inr ⟨hk,hc⟩)
      exact and_congr_left (fun _ => h.trans (hw t))
    exact hd n (by rw [measure_congr hEq]; exact hn)
