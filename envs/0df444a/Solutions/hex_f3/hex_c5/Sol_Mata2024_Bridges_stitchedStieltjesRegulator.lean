-- Prove2me | solution 1 for Mata2024.Bridges.stitchedStieltjesRegulator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:40:54.625513+00:00
-- url     : https://prove2.me/submissions/b7e3a393-c748-40ee-af54-2843a70c071b

import Theorems.hex_7b.hex_c5.Thm_Mata2024_Bridges_stitchedStieltjesCDF
import Theorems.hex_f9.hex_59.Thm_Mata2024_Bridges_stieltjesTranslatedSegment
import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℕ → StieltjesFunction ℝ) (hA : ∀ n t, t < 0 → A n t = 0)
    (τ : ℕ → ℝ) (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) (N : ℝ → ℕ)
    (hN : ∀ t ≥ 0, τ (N t) ≤ t ∧ t < τ (N t+1)) :
    let μ := Measure.sum (fun n => ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s))
    ∃ B : StieltjesFunction ℝ, (∀ t < 0, B t = 0) ∧ B.measure = μ ∧
      ∀ t ≥ 0, B t = (∑ n ∈ Finset.range (N t), leftLim (A n) (τ (n+1)-τ n)) +
        A (N t) (t-τ (N t)) := by
  dsimp only
  let μn (n : ℕ) := ((A n).measure.restrict (Iio (τ (n+1)-τ n))).map (fun s => τ n+s)
  let μ := Measure.sum μn
  let U (n : ℕ) := ∑ j ∈ Finset.range n,leftLim (A j) (τ (j+1)-τ j)
  let B (t : ℝ) := (μ (Iic t)).toReal
  have hAn (n : ℕ) (s : ℝ) : 0 ≤ A n s := by
    let u := min (s-1) (-1)
    have hu : u < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have hus : u ≤ s := (min_le_left _ _).trans (by linarith)
    exact hA n u hu ▸ (A n).mono hus
  have hUn (n : ℕ) : 0 ≤ U n := Finset.sum_nonneg (fun j _ => (hAn j (τ (j+1)-τ j-1)).trans
    ((A j).mono.le_leftLim (by linarith)))
  have he (t : ℝ) (ht : 0 ≤ t) : μ (Iic t) =
      ENNReal.ofReal (U (N t)+A (N t) (t-τ (N t))) :=
    Mata2024.Bridges.stitchedStieltjesCDF A hA τ hτ t (N t) (hN t ht).1 (hN t ht).2
  have hz (t : ℝ) (ht : t < 0) : μ (Iic t) = 0 := by
    rw [Measure.sum_apply _ measurableSet_Iic]
    have hzero (n : ℕ) : μn n (Iic t) = 0 := by
      have h := (Mata2024.Bridges.stieltjesTranslatedSegment (A n) (hA n) (τ n)
        (τ (n+1)) (hτ (Nat.lt_succ_self n))).2 t
      have hn : 0 ≤ τ n := hτ₀ ▸ hτ.monotone (Nat.zero_le n)
      have ht' : t < τ n := ht.trans_le hn
      change μn n (Iic t) = _ at h
      rw [h,if_pos (ht'.trans (hτ (Nat.lt_succ_self n))),hA n _ (sub_neg.mpr ht'),ENNReal.ofReal_zero]
    simp_rw [hzero,tsum_zero]
  have hf (t : ℝ) : μ (Iic t) ≠ ⊤ := by
    by_cases ht : 0 ≤ t
    · rw [he t ht]; exact ENNReal.ofReal_ne_top
    · rw [hz t (lt_of_not_ge ht)]; simp
  have hformula (t : ℝ) (ht : 0 ≤ t) : B t = U (N t)+A (N t) (t-τ (N t)) := by
    unfold B
    rw [he t ht,ENNReal.toReal_ofReal (add_nonneg (hUn _) (hAn _ _))]
  have hzero (t : ℝ) (ht : t < 0) : B t = 0 := by simp [B,hz t ht]
  have hMon : Monotone B := fun s t hst => ENNReal.toReal_mono (hf t)
    (measure_mono (Iic_subset_Iic.mpr hst))
  have hRC (t : ℝ) : ContinuousWithinAt B (Ici t) t := by
    by_cases ht : 0 ≤ t
    · let n := N t
      have hn := hN t ht
      have hPP (s : ℝ) (hs : t ≤ s) (hS : s < τ (n+1)) : N s = n := by
        have hI := hN s (ht.trans hs)
        apply le_antisymm
        · by_contra! h
          exact hS.not_ge ((hτ.monotone (Nat.succ_le_iff.mpr h)).trans hI.1)
        · by_contra! h
          exact hI.2.not_ge ((hτ.monotone (Nat.succ_le_iff.mpr h)).trans (hn.1.trans hs))
      have hc : ContinuousWithinAt (fun s : ℝ => U n + A n (s-τ n)) (Ici t) t := by
        have hm : MapsTo (fun s : ℝ => s-τ n) (Ici t) (Ici (t-τ n)) :=
          fun _ hs => show t-τ n ≤ _ from sub_le_sub_right hs _
        have hSub : ContinuousWithinAt (fun s : ℝ => s-τ n) (Ici t) t :=
          (continuous_id.sub (continuous_const (y := τ n))).continuousWithinAt
        exact continuousWithinAt_const.add
          (ContinuousWithinAt.comp (f := fun s : ℝ => s-τ n) (g := fun s : ℝ => A n s)
            ((A n).right_continuous (t-τ n)) hSub hm)
      apply hc.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn.2)] with s hs hS
      have hEq := hformula s (ht.trans hs)
      rw [hPP s hs hS] at hEq
      exact hEq
    · have hlt : t < 0 := lt_of_not_ge ht
      apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with s hs
      exact hzero s hs
  let F : StieltjesFunction ℝ := ⟨B,hMon,hRC⟩
  have hB0 : Tendsto F atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hzero x hx).symm
  have hEq (t : ℝ) : F.measure (Iic t) = μ (Iic t) := by
    rw [F.measure_Iic hB0,sub_zero]
    exact ENNReal.ofReal_toReal (hf t)
  refine ⟨F,hzero,?_,hformula⟩
  apply Measure.ext_of_Ioc'
  · intro l u h
    exact ne_top_of_le_ne_top (by rw [hEq]; exact hf u)
      (measure_mono (show Ioc l u ⊆ Iic u from fun _ hz => hz.2))
  · intro l u h
    have hh := measure_sdiff (μ := μ) (Iic_subset_Iic.mpr h.le) nullMeasurableSet_Iic (hf l)
    rw [Iic_sdiff_Iic] at hh
    rw [F.measure_Ioc,hh,← hEq u,← hEq l,F.measure_Iic hB0,F.measure_Iic hB0,sub_zero,sub_zero,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
