-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:18:11.832582+00:00
-- url     : https://prove2.me/submissions/21f5aae7-5072-41c3-a375-c013ded13754

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem rat_negative_before {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (w : Ω) (s : Time) (t : Mass)
    (hs : X.path s w < 0) (hst : (s : Mass) < t) :
    ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < t ∧
      X.path (Real.toNNReal (q : ℝ)) w < 0 := by
  have hn := (hX.1 w s).eventually (gt_mem_nhds hs)
  have ht : ∀ᶠ r : Time in nhdsWithin s (Ici s), (r : Mass) < t :=
    nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds hst))
  have hnht := hn.and ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnht
  let b := Real.toNNReal ((s : ℝ) + ε / 2)
  have hb : (b : ℝ) = (s : ℝ) + ε / 2 := Real.coe_toNNReal _ (by positivity)
  have hsb : s < b := by
    apply NNReal.coe_lt_coe.mp
    rw [hb]
    linarith
  obtain ⟨q, _, hq₁, hq₂⟩ :=
    ENNReal.lt_iff_exists_rat_btwn.mp (ENNReal.coe_lt_coe.mpr hsb)
  let r := Real.toNNReal (q : ℝ)
  have hr₁ : s < r := ENNReal.coe_lt_coe.mp hq₁
  have hr₂ : r < b := ENNReal.coe_lt_coe.mp hq₂
  have hdist : dist r s < ε := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr₁.le))]
    have hh := NNReal.coe_lt_coe.mpr hr₂
    rw [hb] at hh
    linarith
  obtain ⟨hneg, hcut⟩ := hball ⟨Metric.mem_ball.mpr hdist, hr₁.le⟩
  exact ⟨q,hcut,hneg⟩

/-- The actual strict negative passage time is measurable by testing the
right-continuous path at countably many rational times. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) :
    Measurable (Levy.firstStrictNegative X.path) := by
  classical
  apply measurable_of_Iio
  intro t
  let A := fun q : ℚ => if (Real.toNNReal (q : ℝ) : Mass) < t
    then (X.path (Real.toNNReal (q : ℝ))) ⁻¹' Iio 0 else ∅
  have hE : (Levy.firstStrictNegative X.path) ⁻¹' Iio t = ⋃ q : ℚ, A q := by
    ext w
    constructor
    · intro hw
      change sInf {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0} < t at hw
      obtain ⟨s, ⟨hfin, hneg⟩, hst⟩ := sInf_lt_iff.mp hw
      rw [← ENNReal.coe_toNNReal hfin] at hst
      obtain ⟨q,hqt,hqneg⟩ := rat_negative_before X hX w s.toNNReal t hneg hst
      exact mem_iUnion.mpr ⟨q, by simpa [A,hqt] using hqneg⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      by_cases hqt : (Real.toNNReal (q : ℝ) : Mass) < t
      · have hqneg : X.path (Real.toNNReal (q : ℝ)) w < 0 := by simpa [A,hqt] using hq
        change sInf {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0} < t
        exact sInf_lt_iff.mpr ⟨(Real.toNNReal (q : ℝ) : Mass),
          ⟨ENNReal.coe_ne_top, by simpa using hqneg⟩, hqt⟩
      · simp [A,hqt] at hq
  rw [hE]
  apply MeasurableSet.iUnion
  intro q
  unfold A
  split
  · exact X.coordinate_measurable _ measurableSet_Iio
  · exact MeasurableSet.empty
