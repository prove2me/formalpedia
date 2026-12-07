-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiMeas.inverse_clock_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T19:36:20.115478+00:00
-- url     : https://prove2.me/submissions/429b87b0-1887-476f-bc98-ac5223b968ed

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_7d.hex_65.Thm_Kyprianou_Ch10_LampertiMeas_reciprocal_clock_measurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The reciprocal clock is monotone in its time argument. -/
private theorem reciprocal_mono {Ω : Type*} (X : Time → Ω → ℝ) (ω : Ω)
    {a b : Time} (h : a ≤ b) :
    Clock.reciprocal X ω a ≤ Clock.reciprocal X ω b :=
  lintegral_mono_set (Icc_subset_Icc le_rfl (by exact_mod_cast h))

/-- The generalised inverse of the reciprocal clock at a fixed level is
measurable: its sublevel sets are countable unions over rational times,
using monotonicity of the clock. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (u : Mass) :
    Measurable (fun ω => Clock.inverse (Clock.reciprocal X.path ω) u) := by
  classical
  have hL1 := Kyprianou.Ch10.LampertiMeas.reciprocal_clock_measurable X hX
  apply measurable_of_Iio
  intro c
  let A := fun q : ℚ => if (Real.toNNReal (q : ℝ) : Mass) < c
    then {ω | u < Clock.reciprocal X.path ω (Real.toNNReal (q : ℝ))} else ∅
  have hE : (fun ω => Clock.inverse (Clock.reciprocal X.path ω) u) ⁻¹' Iio c
      = ⋃ q : ℚ, A q := by
    ext ω
    constructor
    · intro hw
      change sInf {t : Mass | t ≠ ⊤ ∧ u < Clock.reciprocal X.path ω t.toNNReal} < c at hw
      obtain ⟨s, ⟨hfin, hs⟩, hsc⟩ := sInf_lt_iff.mp hw
      rw [← ENNReal.coe_toNNReal hfin] at hsc hs
      by_cases hc : c = ⊤
      · obtain ⟨q, hq⟩ := exists_rat_gt (s.toNNReal : ℝ)
        have hq0 : (0:ℝ) ≤ (q : ℝ) := le_trans (by positivity) hq.le
        have hqs : s < (Real.toNNReal (q : ℝ) : Mass) := by
          rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
            Real.coe_toNNReal _ hq0]
          exact hq
        have hqc : (Real.toNNReal (q : ℝ) : Mass) < c :=
          hc.symm ▸ lt_top_iff_ne_top.mpr ENNReal.coe_ne_top
        have hle : s.toNNReal ≤ Real.toNNReal (q : ℝ) := by
          have h2 : (s.toNNReal : Mass) ≤ (Real.toNNReal (q : ℝ) : Mass) := by
            rw [ENNReal.coe_toNNReal hfin]
            exact hqs.le
          exact ENNReal.coe_le_coe.mp h2
        have huq : u < Clock.reciprocal X.path ω (Real.toNNReal (q : ℝ)) :=
          lt_of_lt_of_le hs (reciprocal_mono X.path ω hle)
        exact mem_iUnion.mpr ⟨q, by simpa [A, hqc] using huq⟩
      · have hcfin : c ≠ ⊤ := hc
        rw [← ENNReal.coe_toNNReal hcfin] at hsc
        obtain ⟨q, -, hq₁, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hsc
        have hqs : s < (Real.toNNReal (q : ℝ) : Mass) := by
          rw [← ENNReal.coe_toNNReal hfin]
          exact hq₁
        have hqc : (Real.toNNReal (q : ℝ) : Mass) < c := by
          rw [← ENNReal.coe_toNNReal hcfin]
          exact hq₂
        have hle : s.toNNReal ≤ Real.toNNReal (q : ℝ) :=
          ENNReal.coe_le_coe.mp hq₁.le
        have huq : u < Clock.reciprocal X.path ω (Real.toNNReal (q : ℝ)) :=
          lt_of_lt_of_le hs (reciprocal_mono X.path ω hle)
        exact mem_iUnion.mpr ⟨q, by simpa [A, hqc] using huq⟩
    · intro hw
      obtain ⟨q, hq⟩ := mem_iUnion.mp hw
      by_cases hqc : (Real.toNNReal (q : ℝ) : Mass) < c
      · have huq : u < Clock.reciprocal X.path ω (Real.toNNReal (q : ℝ)) := by
          simpa [A, hqc] using hq
        change sInf {t : Mass | t ≠ ⊤ ∧ u < Clock.reciprocal X.path ω t.toNNReal} < c
        refine sInf_lt_iff.mpr ⟨(Real.toNNReal (q : ℝ) : Mass),
          ⟨ENNReal.coe_ne_top, ?_⟩, hqc⟩
        simpa using huq
      · simp [A, hqc] at hq
  rw [hE]
  apply MeasurableSet.iUnion
  intro q
  unfold A
  split
  · exact hL1 _ measurableSet_Ioi
  · exact MeasurableSet.empty
