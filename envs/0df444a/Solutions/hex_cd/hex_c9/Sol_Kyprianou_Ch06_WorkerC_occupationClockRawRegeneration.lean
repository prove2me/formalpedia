-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.occupationClockRawRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:31:31.309836+00:00
-- url     : https://prove2.me/submissions/c9d89c77-20bf-42ac-8dd3-a594b96465b7

import Theorems.hex_78.hex_48.Thm_Kyprianou_Ch06_WorkerC_transportLocalTimeRegeneration
import Theorems.hex_c8.hex_77.Thm_Kyprianou_Ch06_WorkerC3_occupationIncrementAtContact
import Theorems.hex_1e.hex_a4.Thm_Kyprianou_Ch06_WorkerC3_maximumOccupationRawPathFunctional
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 ProbabilityTheory
set_option autoImplicit false

/-- The occupation clock inherits the original local-time regeneration
by replacing the clock coordinate with a measurable occupation functional. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hReg : LocalTimeRegeneration P F X L)
    (hA : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w))
    (hOcc : ∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    LocalTimeRegeneration P F X A := by
  classical
  let path := NNReal → Real × Real × NNReal
  let raw : path → (NNReal → Real) := fun z t => (z t).1
  have hraw : Measurable raw := measurable_pi_lambda _ fun t => (measurable_pi_apply t).fst
  choose H hH hHE using fun t => Kyprianou.Ch06.WorkerC3.maximumOccupationRawPathFunctional t
  let G : path → path := fun z t => ((z t).1,(z t).2.1,(H t (raw z)).toNNReal)
  have hG : Measurable G := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply t).fst.prodMk
      ((measurable_pi_apply t).snd.fst.prodMk (ENNReal.measurable_toNNReal.comp ((hH t).comp hraw)))
  have hCad := cadlagFromPathRegularity P X hX.2.2.2.2
  obtain ⟨C,hC,hCE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  apply Kyprianou.Ch06.WorkerC.transportLocalTimeRegeneration P F X L A hReg G hG
  · filter_upwards [hOcc,hCad] with w hw hc
    funext t
    have hEq : H t (raw (OriginalLocalTimeTriple X L w)) = (A t w : ENNReal) := by
      rw [show raw (OriginalLocalTimeTriple X L w) = fun u => X u w from rfl,
        hHE t _ hc,hw t]
      rfl
    simp [G,OriginalLocalTimeTriple,hEq,(hA w).1]
  · intro T hT hContact
    have hContactAE : ∀ᵐ w ∂P, T w ≠ ⊤ →
        X ((T w).untopD 0) w = runningMaximum X ((T w).untopD 0) w := by
      have hh : ∀ᵐ w ∂P, ¬ (T w ≠ ⊤ ∧
        X ((T w).untopD 0) w ≠ runningMaximum X ((T w).untopD 0) w) :=
        ae_iff.mpr (by simpa only [not_not,Set.setOf_mem_eq] using hContact)
      filter_upwards [hh] with w hw hf
      by_contra hn
      exact hw ⟨hf,hn⟩
    filter_upwards [hOcc,hX.2.2.2.2,hCE,hContactAE] with w ho hx hce hc hf
    let s := (T w).untopD 0
    let Y : NNReal → Omega → Real := fun u v => X (s+u) v-X s v
    have hb (r : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 r) := by
      obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with he | he
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact he) r
      exact ⟨b,fun v ⟨u,hu,hv⟩ => hv ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
    have hCm : MeasurableSet (MaximumContactTimes X w) := by
      have hh : MaximumContactTimes X w = (fun u : NNReal => (u,w)) ⁻¹' C := by
        ext u
        exact (hce u).symm
      rw [hh]
      exact hC.preimage (measurable_id.prodMk measurable_const)
    have hRaw : raw (ShiftedLocalTimeTriple X L T w) = fun u => Y u w := by
      funext u
      simp [raw,ShiftedLocalTimeTriple,hf,Y,s]
    have hYC : IsCadlag (fun u => Y u w) := by
      have hR (t : NNReal) := (hx t).1
      have hLeft (t : NNReal) (ht : 0 < t) : ∃ y : Real,
          Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds y) :=
        (hx t).2.resolve_left (ne_of_gt ht)
      have h := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) s (X s w) 0 ⊤ hR hLeft
      simp only [ne_eq,not_true_eq_false,false_and,if_false] at h
      intro t
      refine ⟨h.1 t,?_⟩
      by_cases ht0 : t = 0
      · subst t
        simp [IsCadlagAt]
      · exact h.2 t (pos_iff_ne_zero.mpr ht0)
    funext t
    have hInc := Kyprianou.Ch06.WorkerC3.occupationIncrementAtContact X w
      (fun u => A u w) s t (hc hf) hb hCm (hA w).2 ho
    have hEq : H t (raw (ShiftedLocalTimeTriple X L T w)) =
        ((A (s+t) w-A s w : NNReal) : ENNReal) := by
      rw [hRaw,hHE t _ hYC,hInc]
      rfl
    dsimp only [G]
    rw [hEq]
    simp [ShiftedLocalTimeTriple,hf,s]
