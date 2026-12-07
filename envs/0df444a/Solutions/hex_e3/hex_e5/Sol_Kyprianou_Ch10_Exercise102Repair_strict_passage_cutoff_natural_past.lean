-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.strict_passage_cutoff_natural_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:18:28.57006+00:00
-- url     : https://prove2.me/submissions/603a980a-acd9-4abb-8118-67083e32d84f

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (G : Set ℝ) (hG : IsOpen G) (r : Time) :
    MeasurableSet[levyNaturalPast X r]
      {w | sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w ∈ G} < (r : Mass)} := by
  let I := {q : ℚ // 0 < Real.toNNReal (q : ℝ) ∧ Real.toNNReal (q : ℝ) < r}
  let E (q : I) := {w : Ω | X.path (Real.toNNReal (q.1 : ℝ)) w ∈ G}
  have hEq : {w | sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w ∈ G} < (r : Mass)}
      = ⋃ q : I, E q := by
    ext w
    constructor
    · intro hw
      change sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w ∈ G} < (r : Mass) at hw
      obtain ⟨t,⟨htf,ht0,htG⟩,htr⟩ := sInf_lt_iff.mp hw
      let s := t.toNNReal
      have hsr : s < r := by
        exact ENNReal.coe_lt_coe.mp (by simpa only [s,ENNReal.coe_toNNReal htf] using htr)
      have hs0 : 0 < s := by
        exact ENNReal.coe_pos.mp (by simpa only [s,ENNReal.coe_toNNReal htf] using ht0)
      have H := (hX.1 w s).eventually (hG.mem_nhds htG)
      have H' : ∀ᶠ u in nhdsWithin s (Ici s), u < r :=
        nhdsWithin_le_nhds (gt_mem_nhds hsr)
      obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp (H.and H')
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ)+d by linarith)
      let v := Real.toNNReal (q : ℝ)
      have hv : (v : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (s.coe_nonneg.trans hq.le)
      have hsv : s < v := by
        rw [← NNReal.coe_lt_coe,hv]
        exact hq
      have hdist : v ∈ Metric.ball s d := by
        rw [Metric.mem_ball,NNReal.dist_eq,hv,abs_of_nonneg (sub_nonneg.mpr hq.le)]
        linarith
      obtain ⟨hVG,hVr⟩ := hball ⟨hdist,hsv.le⟩
      exact mem_iUnion.mpr ⟨⟨q,hs0.trans hsv,hVr⟩,hVG⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      change sInf {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w ∈ G} < (r : Mass)
      change X.path (Real.toNNReal (q.1 : ℝ)) w ∈ G at hq
      exact sInf_lt_iff.mpr ⟨(Real.toNNReal (q.1 : ℝ) : Mass),
        ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr q.2.1,by simpa using hq⟩,
        ENNReal.coe_lt_coe.mpr q.2.2⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun q =>
    (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2
      _ _ q.2.2.le hG.measurableSet)
