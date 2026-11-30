-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousInverseOccupationSlopeAtAELevels
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:46:26.146403+00:00
-- url     : https://prove2.me/submissions/00b80e8a-bec2-47c7-b795-c0eaff573932

import Theorems.hex_e9.hex_42.Thm_Kyprianou_Ch06_WorkerC_noncontactClockImageCountable
import Theorems.hex_a2.hex_d4.Thm_Kyprianou_Ch06_WorkerC_continuousClockInverseInterval
import Theorems.hex_ce.hex_50.Thm_Kyprianou_Ch06_WorkerC_inverseClockSingularRemainder
import Theorems.hex_1f.hex_6d.Thm_Kyprianou_Ch06_WorkerC_inverseSlopeFromSingularRemainder
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Mathlib.MeasureTheory.Integral.Bochner.Set
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- On every surviving bounded level interval, the pathwise right
inverse derivative is the contact occupation coefficient almost everywhere. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (a H : NNReal)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hC : MeasurableSet (MaximumContactTimes X w))
    (hm : Monotone (fun t => L t w)) (hc : Continuous (fun t => L t w))
    (h0 : L 0 w = 0) (hs : HasLocalTimeSupportAtMaximum X L w)
    (hfin : inverseLocalTime L H w ≠ ⊤)
    (hOcc : ∀ t : NNReal,
      (∫ u in Icc (0 : NNReal) t,
        if X u w = runningMaximum X u w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) =
        (a : Real)*(L t w : Real)) :
    ∀ᵐ x ∂(volume : Measure Real), 0 < x → x < (H : Real) →
      Tendsto (fun h : Real =>
        ((((inverseLocalTime L (x+h).toNNReal w).untopD 0 : NNReal) : Real) -
          (((inverseLocalTime L x.toNNReal w).untopD 0 : NNReal) : Real))/h)
        (nhdsWithin 0 (Ioi 0)) (nhds (a : Real)) := by
  classical
  let R (r : NNReal) := (inverseLocalTime L r w).untopD 0
  have hf (r : NNReal) (hr : r ≤ H) : inverseLocalTime L r w ≠ ⊤ := by
    intro he
    apply hfin
    exact top_unique (he ▸ (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hr)
  have hcoe (r : NNReal) (hr : r ≤ H) :
      inverseLocalTime L r w = (R r : WithTop NNReal) := by
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hf r hr)
    change inverseLocalTime L r w = (↑((inverseLocalTime L r w).untopD 0) : WithTop NNReal)
    rw [← hu,WithTop.untopD_coe]
  have hR : MonotoneOn R (Icc 0 H) := by
    intro u hu v hv huv
    have hh := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 huv
    change inverseLocalTime L u w ≤ inverseLocalTime L v w at hh
    rw [hcoe u hu.2,hcoe v hv.2] at hh
    exact WithTop.coe_le_coe.mp hh
  have hcut (r : NNReal) (hr : r ≤ H) : {t | r < L t w} = Ioi (R r) :=
    Kyprianou.Ch06.WorkerC.continuousClockInverseInterval L w hm hc h0 r (R r) (hcoe r hr)
  have hCount := Kyprianou.Ch06.WorkerC.noncontactClockImageCountable X L w hX hb hs
  let V := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  let C := MaximumContactTimes X w
  have hOcc' (r : NNReal) (hr : r ≤ H) :
      (V (C ∩ Icc 0 (R r))).toReal = (a : Real)*(r : Real) := by
    have h := hOcc (R r)
    have he : L (R r) w = r :=
      (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hm hc h0 r (R r) (hcoe r hr)).1
    rw [he] at h
    change (∫ u in Icc (0 : NNReal) (R r), C.indicator (fun _ => (1 : Real)) u ∂V) = _ at h
    rw [integral_indicator hC,integral_const] at h
    simp only [Measure.real,smul_eq_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.restrict_apply hC] at h
    simpa [Measure.real] using h
  obtain ⟨mu,hmu,hsing,hMass⟩ := Kyprianou.Ch06.WorkerC.inverseClockSingularRemainder
    (fun t => L t w) R C hc.measurable hC hCount H a hR hcut hOcc'
  letI := hmu
  exact Kyprianou.Ch06.WorkerC.inverseSlopeFromSingularRemainder R H a mu hsing hR hMass
