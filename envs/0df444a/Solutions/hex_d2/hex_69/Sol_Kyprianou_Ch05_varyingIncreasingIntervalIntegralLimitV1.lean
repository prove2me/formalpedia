-- Prove2me | solution 1 for Kyprianou.Ch05.varyingIncreasingIntervalIntegralLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:00:01.742651+00:00
-- url     : https://prove2.me/submissions/cdb76bd1-635e-4e09-8221-2c68b8812038

import Theorems.hex_89.hex_7f.Thm_Kyprianou_Ch05_finiteIntervalUniformIntegralErrorV1
import Theorems.hex_59.hex_63.Thm_Kyprianou_Ch05_increasingIntervalIntegralLimitV1
import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Variable integrands converging uniformly on a compact interval have convergent integrals. -/
theorem solution {I : Type} (l : Filter I) [l.IsCountablyGenerated] (M : I → Measure Real)
    (R : Measure Real) (a b : Real) (hab : a < b) (F : I → Real → Real)
    (g : Real → Real) (hg : Measurable g) (hc : ContinuousOn g (Icc a b))
    (hm : StrictMonoOn g (Icc a b)) (hn : 0 ≤ g a)
    (hF : ∀ᶠ i in l, Measurable (F i))
    (hfin : ∀ i, M i (Ioc a b) < ⊤) (hfinR : R (Ioc a b) < ⊤)
    (hlim : ∀ r ∈ Icc a b, Tendsto (fun i => (M i (Ioc r b)).toReal)
      l (nhds (R (Ioc r b)).toReal))
    (hu : ∀ e : Real, 0 < e → ∀ᶠ i in l, ∀ z ∈ Ioc a b, |F i z-g z| ≤ e) :
    Tendsto (fun i => ∫ z in Ioc a b, F i z ∂(M i)) l (nhds (∫ z in Ioc a b, g z ∂(R))) := by
  let C := (R (Ioc a b)).toReal+1
  have hC : ∀ᶠ i in l, (M i (Ioc a b)).toReal ≤ C :=
    ((tendsto_order.1 (hlim a ⟨le_rfl,hab.le⟩)).2 C (by dsimp [C]; linarith)).mono
      (fun _ hi => hi.le)
  have hi : ∀ᶠ i in l, IntegrableOn (F i) (Ioc a b) (M i) ∧
      IntegrableOn g (Ioc a b) (M i) := by
    filter_upwards [hF,hu 1 zero_lt_one] with i hmi hui
    letI : IsFiniteMeasure ((M i).restrict (Ioc a b)) := ⟨by simpa using hfin i⟩
    have hb (z : Real) (hz : z ∈ Ioc a b) : 0 ≤ g z ∧ g z ≤ g b :=
      ⟨hn.trans (hm.monotoneOn ⟨le_rfl,hab.le⟩ ⟨hz.1.le,hz.2⟩ hz.1.le),
        hm.monotoneOn ⟨hz.1.le,hz.2⟩ ⟨hab.le,le_rfl⟩ hz.2⟩
    constructor
    · apply Integrable.of_bound hmi.aestronglyMeasurable (g b+1)
      filter_upwards [ae_restrict_mem (μ := M i) measurableSet_Ioc] with z hz
      rw [Real.norm_eq_abs,abs_le]
      have hh := abs_le.mp (hui z hz)
      exact ⟨by linarith [(hb z hz).1,(hb z hz).2],by linarith [(hb z hz).2]⟩
    · apply Integrable.of_bound hg.aestronglyMeasurable (g b)
      filter_upwards [ae_restrict_mem (μ := M i) measurableSet_Ioc] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (hb z hz).1]
      exact (hb z hz).2
  have hE := Kyprianou.Ch05.finiteIntervalUniformIntegralErrorV1 l M a b F g C
    (Eventually.of_forall hfin) hC hi hu
  have hG := Kyprianou.Ch05.increasingIntervalIntegralLimitV1 l M R a b hab g hg hc hm hn
    hfin hfinR hlim
  simpa only [sub_add_cancel,zero_add] using hE.add hG
