-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.adaptedContinuousOccupationClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:13:19.654442+00:00
-- url     : https://prove2.me/submissions/93e2414e-d5c6-4428-a689-925d16b816aa

import Theorems.hex_10.hex_bc.Thm_Kyprianou_Ch06_WorkerC_clockLeftContactProgressiveDetector
import Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Lipschitz
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- A raw-filtration adapted version of contact occupation with globally
monotone, one-Lipschitz sample paths, without usual filtration assumptions. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsContinuousLocalTimeAtMaximum P F X L) :
    let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
    ∃ A : NNReal → Omega → NNReal,
      (∀ t, @Measurable Omega NNReal (F t) inferInstance (A t)) ∧
      (∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ LipschitzWith 1 (fun t => A t w)) ∧
      (∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) = mu (MaximumContactTimes X w ∩ Icc 0 t)) ∧
      ∀ᵐ w ∂P, ∀ t, (A t w : Real) =
        ∫ s in Icc 0 t, if X s w = runningMaximum X s w then (1 : Real) else 0 ∂mu := by
  classical
  dsimp only
  let mu := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hlen (a b : NNReal) (hab : a ≤ b) :=
    Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval a b hab
  have hsingle (a : NNReal) : mu {a} = 0 := by
    have he : Real.toNNReal ⁻¹' ({a} : Set NNReal) ∩ Ici (0 : Real) = {(a : Real)} := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,mem_Ici]
      constructor
      · rintro ⟨hx,h0⟩
        have h := congrArg (fun y : NNReal => (y : Real)) hx
        simpa [Real.coe_toNNReal x h0] using h
      · intro hx
        subst x
        exact ⟨Real.toNNReal_coe,NNReal.coe_nonneg a⟩
    rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
      Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _)),he]
    exact measure_singleton _
  letI : NullSingletonClass mu := ⟨hsingle⟩
  obtain ⟨C,_,_,hProg,hDet⟩ := Kyprianou.Ch06.WorkerC.clockLeftContactProgressiveDetector
    F hL.1 X L hL.2.1
  let B (w : Omega) (t : NNReal) := {s | (s,w) ∈ C ∧ s ≤ t}
  let A (t : NNReal) (w : Omega) := (mu (B w t)).toNNReal
  have hbound (w : Omega) (t : NNReal) : mu (B w t) ≤ (t : ENNReal) := by
    calc
      mu (B w t) ≤ mu (Icc 0 t) := measure_mono (fun s hs => ⟨zero_le,hs.2⟩)
      _ = (t : ENNReal) := by simpa [mu,ENNReal.ofReal_coe_nnreal] using (hlen 0 t zero_le).1
  have hfin (w : Omega) (t : NNReal) : mu (B w t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hbound w t)
  have hA (w : Omega) (t : NNReal) : (A t w : ENNReal) = mu (B w t) :=
    ENNReal.coe_toNNReal (hfin w t)
  have hmono (w : Omega) : Monotone (fun t => A t w) := by
    intro a b hab
    apply ENNReal.coe_le_coe.mp
    rw [hA,hA]
    exact measure_mono (fun s hs => ⟨hs.1,hs.2.trans hab⟩)
  have hdiff (w : Omega) (a b : NNReal) (hab : a ≤ b) :
      A b w ≤ A a w + (b-a) := by
    have hsub : B w b ⊆ B w a ∪ Ioc a b := by
      intro s hs
      by_cases h : s ≤ a
      · exact Or.inl ⟨hs.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hs.2⟩
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_add,hA,hA]
    calc
      mu (B w b) ≤ mu (B w a ∪ Ioc a b) := measure_mono hsub
      _ ≤ mu (B w a) + mu (Ioc a b) := measure_union_le _ _
      _ = mu (B w a) + ((b-a : NNReal) : ENNReal) := by
        rw [show mu (Ioc a b) = ((b-a : NNReal) : ENNReal) by
          have hh := (hlen a b hab).2
          rw [← NNReal.coe_sub hab,ENNReal.ofReal_coe_nnreal] at hh
          exact hh]
  have hdist (w : Omega) (a b : NNReal) (hab : a ≤ b) :
      dist (A a w) (A b w) ≤ dist a b := by
    have hm := hmono w hab
    have hh := hdiff w a b hab
    rw [NNReal.dist_eq,NNReal.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hm)),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hab))]
    have hh' : (A b w : Real) ≤ (A a w : Real)+((b : Real)-(a : Real)) := by
      exact_mod_cast (show (A b w : Real) ≤ ((A a w + (b-a)) : NNReal) from by exact_mod_cast hh)
    linarith
  have he : ∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) = mu (MaximumContactTimes X w ∩ Icc 0 t) := by
    filter_upwards [hX.2.2.2.2,hL.2.2.1] with w hx hl t
    have hb (r : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 r) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact h) r
      exact ⟨b,fun v ⟨u,hu,hv⟩ => hv ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    have hc := hDet w (fun r => (hx r).1) hb hl.1 hl.2.2.2
    rw [hA]
    apply measure_congr
    have hh : ∀ᵐ s ∂mu, s ∉
      (({r | (r,w) ∈ C} \ MaximumContactTimes X w) ∪
        (MaximumContactTimes X w \ {r | (r,w) ∈ C})) := by
      apply ae_iff.mpr
      simpa only [not_not,Set.setOf_mem_eq] using hc.measure_zero mu
    filter_upwards [hh] with s hs
    apply propext
    change ((s,w) ∈ C ∧ s ≤ t) ↔ (s ∈ MaximumContactTimes X w ∧ s ∈ Icc 0 t)
    have heq : (s,w) ∈ C ↔ s ∈ MaximumContactTimes X w := by
      constructor
      · intro hc
        by_contra hn
        exact hs (Or.inl ⟨hc,hn⟩)
      · intro hc
        by_contra hn
        exact hs (Or.inr ⟨hc,hn⟩)
    rw [heq]
    simp [mem_Icc,zero_le]
  refine ⟨A,?_,?_,?_,?_⟩
  · intro t
    letI : MeasurableSpace Omega := F t
    have hm : Measurable (fun w => mu {s : NNReal | (s,w) ∈
        {z : NNReal × Omega | z.1 ≤ t ∧ z ∈ C}}) :=
      measurable_measure_prodMk_right (μ := mu) (hProg t)
    apply ENNReal.measurable_toNNReal.comp
    convert hm using 1
    ext w
    congr 1
    ext s
    exact and_comm
  · intro w
    refine ⟨?_,hmono w,LipschitzWith.of_dist_le_mul ?_⟩
    · apply le_antisymm _ bot_le
      apply ENNReal.coe_le_coe.mp
      rw [hA]
      exact hbound w 0
    · intro a b
      simp only [NNReal.coe_one,one_mul]
      rcases le_total a b with h | h
      · exact hdist w a b h
      · rw [dist_comm (A a w),dist_comm a]
        exact hdist w b a h
  · exact he
  · obtain ⟨D,hD,hDE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
    filter_upwards [he,hDE] with w hw hD' t
    have hCm : MeasurableSet (MaximumContactTimes X w) := by
      have hh : MaximumContactTimes X w = (fun s : NNReal => (s,w)) ⁻¹' D := by
        ext s
        exact (hD' s).symm
      rw [hh]
      exact hD.preimage (measurable_id.prodMk measurable_const)
    change (A t w : Real) =
      ∫ s in Icc 0 t, (MaximumContactTimes X w).indicator (fun _ => (1 : Real)) s ∂mu
    rw [integral_indicator hCm,integral_const]
    simp only [Measure.real,smul_eq_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Measure.restrict_apply hCm,← hw t,ENNReal.coe_toReal]
