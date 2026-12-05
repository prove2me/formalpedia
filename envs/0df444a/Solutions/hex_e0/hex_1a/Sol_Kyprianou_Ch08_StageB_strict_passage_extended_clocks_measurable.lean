-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_passage_extended_clocks_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:57:21.280604+00:00
-- url     : https://prove2.me/submissions/2b0ae389-3a97-42df-b216-97819820c5c0

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Theorems.hex_a4.hex_b6.Thm_Kyprianou_Ch08_StageB_p2m87ex_first_passage_strict_measurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

private theorem measurable_strict_up {Ω : Type} [m : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    @Measurable Ω ℝ≥0∞ _ _ (fun ω => (tauPlus X k ω : ℝ≥0∞)) := by
  have hcap : HasMeasurableRightContinuousPaths X := by
    refine ⟨hm, fun t ω η hη => ?_⟩
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hr ω t) η hη
    refine ⟨δ, hδ, fun s hs hs' => ?_⟩
    have hdist : dist s t < δ := by
      change dist (s : ℝ) (t : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.le)]
      linarith
    simpa only [Real.dist_eq] using h (show s ∈ Ici t by exact_mod_cast hs.le) hdist
  have hfin (t : ℝ≥0) : MeasurableSet {ω | tauPlus X k ω < (t : WithTop ℝ≥0)} := by
    have hn : PerfCorrMSQ.natFiltr X t ≤ m :=
      iSup_le fun s => iSup_le fun _ => Measurable.comap_le (hm s)
    exact hn _ (p2m87ex_first_passage_strict_measurable X k t hcap)
  let F : Ω → ℝ≥0∞ := fun ω => tauPlus X k ω
  change Measurable F
  apply measurable_of_Iio
  intro e
  by_cases ht : e = ⊤
  · subst e
    have hEq : F ⁻¹' Iio (⊤ : ℝ≥0∞) =
        ⋃ n : ℕ, {ω | tauPlus X k ω < ((n : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      constructor
      · intro h
        change (tauPlus X k ω : ℝ≥0∞) < ⊤ at h
        have hf : tauPlus X k ω ≠ (⊤ : WithTop ℝ≥0) := h.ne
        obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hf
        obtain ⟨n, hn⟩ := exists_nat_gt u
        exact mem_iUnion.mpr ⟨n, by
          change tauPlus X k ω < ((n : ℝ≥0) : WithTop ℝ≥0)
          rw [← hu]
          exact WithTop.coe_lt_coe.mpr hn⟩
      · intro h
        obtain ⟨n, hn⟩ := mem_iUnion.mp h
        change (tauPlus X k ω : ℝ≥0∞) < ⊤
        exact hn.trans (WithTop.coe_lt_top _)
    rw [hEq]
    exact MeasurableSet.iUnion fun n => hfin n
  · rw [← ENNReal.coe_toNNReal ht]
    exact hfin e.toNNReal

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (k : ℝ) (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) :
    @Measurable Ω ℝ≥0∞ _ _ (fun ω => (tauPlus X k ω : ℝ≥0∞)) ∧
      @Measurable Ω ℝ≥0∞ _ _ (fun ω => (tauMinus X k ω : ℝ≥0∞)) := by
  refine ⟨measurable_strict_up X k hm hr, ?_⟩
  have he : (fun ω => (tauMinus X k ω : ℝ≥0∞)) =
      fun ω => (tauPlus (fun s w => -X s w) (-k) ω : ℝ≥0∞) := by
    funext ω
    unfold tauPlus tauMinus
    simp only [neg_lt_neg_iff]
  rw [he]
  apply measurable_strict_up
  · exact fun t => (hm t).neg
  · intro ω t
    exact (hr ω t).neg
