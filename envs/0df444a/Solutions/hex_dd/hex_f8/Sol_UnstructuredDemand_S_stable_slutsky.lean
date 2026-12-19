-- Prove2me | solution 1 for UnstructuredDemand.S.stable_slutsky
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:37:31.808928+00:00
-- url     : https://prove2.me/submissions/8f8e9213-de07-4a70-8ba4-a1ed6e375b6c

import Definitions.hex_f2.hex_c2.Def_UnstructuredDemand_Asymptotics_v2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.S
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- Points of continuity of a monotone function are dense. -/
lemma exists_cont_Ioo {f : ℝ → ℝ≥0∞} (hf : Monotone f) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ ContinuousAt f x := by
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo a b ⊆ {x | ¬ ContinuousAt f x} := fun x hx => hcon x hx.1 hx.2
  have hc : (Set.Ioo a b).Countable := hf.countable_not_continuousAt.mono hsub
  have := hc.measure_zero (MeasureTheory.volume)
  rw [Real.volume_Ioo] at this
  simp at this; linarith
lemma measure_eq_zero_of_cont (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → ℝ)
    (hZ : Measurable Z) (z : ℝ) (hc : ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z) :
    μ {ω | Z ω = z} = 0 := by
  have ht : Tendsto (fun k : ℕ => μ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (μ {ω | Z ω ≤ z})) := by
    have h1 : Tendsto (fun k : ℕ => z - 1 / ((k : ℝ) + 1)) atTop (𝓝 z) := by
      have := (tendsto_const_nhds (x := z)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact hc.tendsto.comp h1
  have hle : ∀ k : ℕ, μ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)} + μ {ω | Z ω = z} ≤ μ {ω | Z ω ≤ z} := by
    intro k
    rw [← measure_union]
    · apply measure_mono
      rintro ω (h | h)
      · simp only [Set.mem_ofPred_eq] at h ⊢
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      · simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le
    · rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · exact hZ (measurableSet_singleton z)
  have hlim : μ {ω | Z ω ≤ z} + μ {ω | Z ω = z} ≤ μ {ω | Z ω ≤ z} :=
    le_of_tendsto' (ht.add_const _) hle
  have hfin : μ {ω | Z ω ≤ z} ≠ ∞ := measure_ne_top _ _
  by_contra hne
  have : μ {ω | Z ω ≤ z} < μ {ω | Z ω ≤ z} + μ {ω | Z ω = z} :=
    ENNReal.lt_add_right hfin hne
  exact absurd hlim (not_le.2 this)
/-- Core of Slutsky, with the stable convergence hypothesis unfolded. -/
lemma slutsky_core (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hXY : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ {w | η ≤ |Y n w - X n w|}) atTop (𝓝 0))
    (A : Set Ω) (hA : MeasurableSet A)
    (hconv : ∀ z : ℝ, ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z →
        Tendsto (fun n ↦ μ (A ∩ {ω | X n ω ≤ z})) atTop (𝓝 (μ (A ∩ {ω | Z ω ≤ z}))))
    (z : ℝ) (hz : ContinuousAt (fun y : ℝ ↦ μ {ω | Z ω ≤ y}) z) :
    Tendsto (fun n ↦ μ (A ∩ {ω | Y n ω ≤ z})) atTop (𝓝 (μ (A ∩ {ω | Z ω ≤ z}))) := by
  set F : ℝ → ℝ≥0∞ := fun y => μ {ω | Z ω ≤ y} with hF
  have hFm : Monotone F := fun a b hab => measure_mono fun ω (h : Z ω ≤ a) => le_trans h hab
  have hmeas : ∀ y, MeasurableSet (A ∩ {ω | Z ω ≤ y}) := fun y => hA.inter (hZ measurableSet_Iic)
  set L := μ (A ∩ {ω | Z ω ≤ z})
  have hLfin : L ≠ ∞ := measure_ne_top _ _
  rw [tendsto_order]
  constructor
  ·
    intro a ha
    have hnull : μ {ω | Z ω = z} = 0 := measure_eq_zero_of_cont μ Z hZ z hz
    have hlt : Tendsto (fun k : ℕ => μ (A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)})) atTop
        (𝓝 (μ (⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}))) := by
      apply tendsto_measure_iUnion_atTop
      intro i j hij ω hω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
      refine ⟨hω.1, ?_⟩
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hij 1
      linarith [hω.2]
    have hU : μ (⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) = L := by
      apply le_antisymm
      · apply measure_mono
        intro ω hω
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith [hk.2]
      · calc L ≤ μ ((⋃ k : ℕ, A ∩ {ω | Z ω ≤ z - 1 / ((k : ℝ) + 1)}) ∪ {ω | Z ω = z}) := by
              apply measure_mono
              intro ω hω
              rcases eq_or_lt_of_le (show Z ω ≤ z from hω.2) with h | h
              · exact Or.inr h
              · left
                obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
                exact Set.mem_iUnion.2 ⟨k, hω.1, by
                  show Z ω ≤ z - 1 / ((k : ℝ) + 1); linarith⟩
          _ ≤ _ + μ {ω | Z ω = z} := measure_union_le _ _
          _ = _ := by rw [hnull, add_zero]
    rw [hU] at hlt
    obtain ⟨k, hk⟩ := (hlt.eventually (lt_mem_nhds ha)).exists
    have hkpos : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨z1, hz1a, hz1b, hz1c⟩ := exists_cont_Ioo hFm (show z - 1 / ((k : ℝ) + 1) < z by linarith)
    have hm1 : a < μ (A ∩ {ω | Z ω ≤ z1}) := by
      refine lt_of_lt_of_le hk (measure_mono (μ := μ) ?_)
      intro ω hω
      exact ⟨hω.1, show Z ω ≤ z1 from le_trans (show Z ω ≤ _ from hω.2) hz1a.le⟩
    obtain ⟨c, hac, hcm⟩ := exists_between hm1
    have h1 := (hconv z1 hz1c).eventually (lt_mem_nhds hcm)
    have hca : (0 : ℝ≥0∞) < c - a := tsub_pos_of_lt hac
    have h2 := (hXY (z - z1) (sub_pos.2 hz1b)).eventually (gt_mem_nhds hca)
    filter_upwards [h1, h2] with n hn1 hn2
    by_contra hcon
    push Not at hcon
    have hsub : A ∩ {ω | X n ω ≤ z1} ⊆ (A ∩ {ω | Y n ω ≤ z}) ∪ {w | z - z1 ≤ |Y n w - X n w|} := by
      intro ω hω
      by_cases h : Y n ω ≤ z
      · exact Or.inl ⟨hω.1, h⟩
      · right
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω h ⊢
        rw [abs_of_pos (by linarith [hω.2])]
        linarith [hω.2]
    have := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
    have : c < a + (c - a) := lt_of_lt_of_le hn1 (this.trans (add_le_add hcon hn2.le))
    rw [add_tsub_cancel_of_le hac.le] at this
    exact lt_irrefl _ this
  ·
    intro b hb
    have hdec : Tendsto (fun k : ℕ => μ (A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)})) atTop
        (𝓝 (μ (⋂ k : ℕ, A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)}))) := by
      apply tendsto_measure_iInter_atTop
      · exact fun k => (hmeas _).nullMeasurableSet
      · intro i j hij ω hω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω ⊢
        refine ⟨hω.1, ?_⟩
        have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hij 1
        linarith [hω.2]
      · exact ⟨0, measure_ne_top _ _⟩
    have hI : (⋂ k : ℕ, A ∩ {ω | Z ω ≤ z + 1 / ((k : ℝ) + 1)}) = A ∩ {ω | Z ω ≤ z} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra hc
        push Not at hc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
        linarith [(h k).2]
      · rintro ⟨h1, h2⟩ k
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨h1, by linarith⟩
    rw [hI] at hdec
    obtain ⟨k, hk⟩ := (hdec.eventually (gt_mem_nhds hb)).exists
    have hkpos : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨z2, hz2a, hz2b, hz2c⟩ := exists_cont_Ioo hFm (show z < z + 1 / ((k : ℝ) + 1) by linarith)
    have hm2 : μ (A ∩ {ω | Z ω ≤ z2}) < b := by
      refine lt_of_le_of_lt (measure_mono (μ := μ) ?_) hk
      intro ω hω
      exact ⟨hω.1, show Z ω ≤ _ from le_trans (show Z ω ≤ z2 from hω.2) hz2b.le⟩
    obtain ⟨c, hmc, hcb⟩ := exists_between hm2
    have h1 := (hconv z2 hz2c).eventually (gt_mem_nhds hmc)
    have hbc : (0 : ℝ≥0∞) < b - c := tsub_pos_of_lt hcb
    have h2 := (hXY (z2 - z) (sub_pos.2 hz2a)).eventually (gt_mem_nhds hbc)
    filter_upwards [h1, h2] with n hn1 hn2
    have hsub : A ∩ {ω | Y n ω ≤ z} ⊆ (A ∩ {ω | X n ω ≤ z2}) ∪ {w | z2 - z ≤ |Y n w - X n w|} := by
      intro ω hω
      by_cases h : X n ω ≤ z2
      · exact Or.inl ⟨hω.1, h⟩
      · right
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω h ⊢
        rw [abs_of_neg (by linarith [hω.2])]
        linarith [hω.2]
    calc μ (A ∩ {ω | Y n ω ≤ z}) ≤ _ := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
      _ < c + (b - c) := ENNReal.add_lt_add hn1 hn2
      _ = b := add_tsub_cancel_of_le hcb.le
lemma littleO_one_iff (μ : Measure Ω) (R : ℕ → Ω → ℝ)
    (h : StochLittleO μ R (fun _ => 1)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n => μ {w | η ≤ |R n w|}) atTop (𝓝 0) := by
  intro η hη
  have := (tendstoInMeasure_iff_dist.1 h) η hη
  simpa [Real.dist_eq] using this
/-- (S3) Slutsky for eventwise stable convergence with outer-probability remainders. -/
theorem stable_slutsky (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hXY : StochLittleO μ (fun n w => Y n w - X n w) (fun _ => 1))
    (ℳ : MeasurableSpace Ω) (h : StableInDistribution_v2 μ ℳ X Z) :
    StableInDistribution_v2 μ ℳ Y Z := by
  obtain ⟨hℳ, hZ, hconv⟩ := h
  refine ⟨hℳ, hZ, fun z hz A hA => ?_⟩
  exact slutsky_core (mΩ := mΩ) μ X Y Z hZ (littleO_one_iff (mΩ := mΩ) μ _ hXY) A (hℳ A hA)
    (fun z' hz' => hconv z' hz' A hA) z hz
end UnstructuredDemand.S

open UnstructuredDemand


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hXY : StochLittleO μ (fun n w => Y n w - X n w) (fun _ => 1))
    (ℳ : MeasurableSpace Ω) (h : StableInDistribution_v2 μ ℳ X Z) :
    StableInDistribution_v2 μ ℳ Y Z := by
  exact UnstructuredDemand.S.stable_slutsky (mΩ := mΩ) μ X Y Z hXY ℳ h


