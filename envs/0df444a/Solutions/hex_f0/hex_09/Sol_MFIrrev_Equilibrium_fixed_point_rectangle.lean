-- Prove2me | solution 1 for MFIrrev.Equilibrium.fixed_point_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:05:28.579165+00:00
-- url     : https://prove2.me/submissions/57c88288-3edf-4ea7-9644-218da99a1d35

import Mathlib

open Set Filter Topology

namespace MFIrrevFix

lemma vec_cont1 (d : ℝ) : Continuous fun q : ℝ => (![q, d] : Fin 2 → ℝ) :=
  continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop

lemma vec_cont2 (d : ℝ) : Continuous fun q : ℝ => (![d, q] : Fin 2 → ℝ) :=
  continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop

lemma vec_mem (L U : Fin 2 → ℝ) (q1 q2 : ℝ) (h1 : q1 ∈ Icc (L 0) (U 0)) (h2 : q2 ∈ Icc (L 1) (U 1)) :
    (![q1, q2] : Fin 2 → ℝ) ∈ Icc L U := by
  constructor <;> intro j <;> fin_cases j <;> simp [h1.1, h1.2, h2.1, h2.2]

lemma vec_le (q1 q2 q1' q2' : ℝ) (h1 : q1 ≤ q1') (h2 : q2 ≤ q2') :
    (![q1, q2] : Fin 2 → ℝ) ≤ ![q1', q2'] := by
  intro j; fin_cases j <;> simp [h1, h2]

theorem main (L U : Fin 2 → ℝ) (hLU : ∀ j, L j ≤ U j) (R : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcont : ContinuousOn R (Icc L U)) (hmaps : ∀ Q ∈ Icc L U, R Q ∈ Icc L U)
    (hanti : ∀ Q Q', Q ∈ Icc L U → Q' ∈ Icc L U → Q ≤ Q' → R Q' ≤ R Q) :
    ∃ Q ∈ Icc L U, R Q = Q := by
  set I0 := Icc (L 0) (U 0) with hI0
  set I1 := Icc (L 1) (U 1) with hI1
  -- the second coordinate map and its root
  set g : ℝ → ℝ → ℝ := fun q1 q2 => R ![q1, q2] 1 - q2 with hg
  have g_cont2 : ∀ q1 ∈ I0, ContinuousOn (g q1) I1 := by
    intro q1 hq1
    have : ContinuousOn (fun q2 => R ![q1, q2] 1) I1 :=
      ((continuous_apply 1).comp_continuousOn
        (hcont.comp (vec_cont2 q1).continuousOn (fun q2 hq2 => vec_mem L U q1 q2 hq1 hq2)))
    exact this.sub continuousOn_id
  have g_cont1 : ∀ q2 ∈ I1, ContinuousOn (fun q1 => g q1 q2) I0 := by
    intro q2 hq2
    have : ContinuousOn (fun q1 => R ![q1, q2] 1) I0 :=
      ((continuous_apply 1).comp_continuousOn
        (hcont.comp (vec_cont1 q2).continuousOn (fun q1 hq1 => vec_mem L U q1 q2 hq1 hq2)))
    exact this.sub continuousOn_const
  have g_anti : ∀ q1 ∈ I0, ∀ q2 ∈ I1, ∀ q2' ∈ I1, q2 < q2' → g q1 q2' < g q1 q2 := by
    intro q1 hq1 q2 hq2 q2' hq2' hlt
    have := hanti _ _ (vec_mem L U q1 q2 hq1 hq2) (vec_mem L U q1 q2' hq1 hq2')
      (vec_le q1 q2 q1 q2' le_rfl hlt.le) 1
    simp only [hg]; linarith
  have g_root : ∀ q1 ∈ I0, ∃ q2 ∈ I1, g q1 q2 = 0 := by
    intro q1 hq1
    have hL : 0 ≤ g q1 (L 1) := by
      have := (hmaps _ (vec_mem L U q1 (L 1) hq1 ⟨le_rfl, hLU 1⟩)).1 1
      simp only [hg]; linarith
    have hU : g q1 (U 1) ≤ 0 := by
      have := (hmaps _ (vec_mem L U q1 (U 1) hq1 ⟨hLU 1, le_rfl⟩)).2 1
      simp only [hg]; linarith
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (hLU 1) (g_cont2 q1 hq1) ⟨hU, hL⟩
    exact ⟨c, hc, hc0⟩
  have g_uniq : ∀ q1 ∈ I0, ∀ c ∈ I1, ∀ c' ∈ I1, g q1 c = 0 → g q1 c' = 0 → c = c' := by
    intro q1 hq1 c hc c' hc' h h'
    rcases lt_trichotomy c c' with hlt | heq | hgt
    · have := g_anti q1 hq1 c hc c' hc' hlt; linarith
    · exact heq
    · have := g_anti q1 hq1 c' hc' c hc hgt; linarith
  -- the root function
  classical
  set φ : ℝ → ℝ := fun q1 => if h : q1 ∈ I0 then Classical.choose (g_root q1 h) else L 1 with hφ
  have φ_spec : ∀ q1 ∈ I0, φ q1 ∈ I1 ∧ g q1 (φ q1) = 0 := by
    intro q1 hq1
    simp only [hφ, dif_pos hq1]
    exact Classical.choose_spec (g_root q1 hq1)
  -- comparison with a test point
  have below : ∀ q1 ∈ I0, ∀ d ∈ I1, g q1 d < 0 → φ q1 < d := by
    intro q1 hq1 d hd hneg
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with h | h
    · rw [h] at hneg; linarith [(φ_spec q1 hq1).2]
    · have := g_anti q1 hq1 d hd (φ q1) (φ_spec q1 hq1).1 h
      linarith [(φ_spec q1 hq1).2]
  have above : ∀ q1 ∈ I0, ∀ d ∈ I1, 0 < g q1 d → d < φ q1 := by
    intro q1 hq1 d hd hpos
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with h | h
    · rw [← h] at hpos; linarith [(φ_spec q1 hq1).2]
    · have := g_anti q1 hq1 (φ q1) (φ_spec q1 hq1).1 d hd h
      linarith [(φ_spec q1 hq1).2]
  have φ_cont : ContinuousOn φ I0 := by
    intro q1 hq1
    rw [Metric.continuousWithinAt_iff']
    intro ε hε
    obtain ⟨hφI, hφ0⟩ := φ_spec q1 hq1
    have hup : ∀ᶠ q1' in 𝓝[I0] q1, φ q1' < φ q1 + ε := by
      by_cases hd : φ q1 + ε / 2 ≤ U 1
      · have hdI : φ q1 + ε / 2 ∈ I1 := ⟨by linarith [hφI.1], hd⟩
        have hneg : g q1 (φ q1 + ε / 2) < 0 := by
          have := g_anti q1 hq1 (φ q1) hφI (φ q1 + ε / 2) hdI (by linarith); linarith
        have hev := (g_cont1 _ hdI q1 hq1).eventually (gt_mem_nhds hneg)
        filter_upwards [hev, self_mem_nhdsWithin] with q1' h1 h2
        linarith [below q1' h2 _ hdI h1]
      · filter_upwards [self_mem_nhdsWithin] with q1' h2
        linarith [(φ_spec q1' h2).1.2]
    have hlow : ∀ᶠ q1' in 𝓝[I0] q1, φ q1 - ε < φ q1' := by
      by_cases hd : L 1 ≤ φ q1 - ε / 2
      · have hdI : φ q1 - ε / 2 ∈ I1 := ⟨hd, by linarith [hφI.2]⟩
        have hpos : 0 < g q1 (φ q1 - ε / 2) := by
          have := g_anti q1 hq1 (φ q1 - ε / 2) hdI (φ q1) hφI (by linarith); linarith
        have hev := (g_cont1 _ hdI q1 hq1).eventually (lt_mem_nhds hpos)
        filter_upwards [hev, self_mem_nhdsWithin] with q1' h1 h2
        linarith [above q1' h2 _ hdI h1]
      · filter_upwards [self_mem_nhdsWithin] with q1' h2
        linarith [(φ_spec q1' h2).1.1]
    filter_upwards [hup, hlow] with q1' h1 h2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- the first coordinate
  set h : ℝ → ℝ := fun q1 => R ![q1, φ q1] 0 - q1 with hh
  have hmem : ∀ q1 ∈ I0, (![q1, φ q1] : Fin 2 → ℝ) ∈ Icc L U := fun q1 hq1 =>
    vec_mem L U q1 (φ q1) hq1 (φ_spec q1 hq1).1
  have h_cont : ContinuousOn h I0 := by
    have hv : ContinuousOn (fun q1 => (![q1, φ q1] : Fin 2 → ℝ)) I0 := by
      apply continuousOn_pi.2
      intro j; fin_cases j
      · exact (continuousOn_id' I0 : ContinuousOn (fun y : ℝ => y) I0)
      · exact φ_cont
    exact ((continuous_apply 0).comp_continuousOn (hcont.comp hv hmem)).sub continuousOn_id
  have hL0 : 0 ≤ h (L 0) := by
    have := (hmaps _ (hmem (L 0) ⟨le_rfl, hLU 0⟩)).1 0
    simp only [hh]; simp at this; linarith
  have hU0 : h (U 0) ≤ 0 := by
    have := (hmaps _ (hmem (U 0) ⟨hLU 0, le_rfl⟩)).2 0
    simp only [hh]; simp at this; linarith
  obtain ⟨q1, hq1, hq10⟩ := intermediate_value_Icc' (hLU 0) h_cont ⟨hU0, hL0⟩
  refine ⟨![q1, φ q1], hmem q1 hq1, ?_⟩
  funext j
  fin_cases j
  · simp only [hh] at hq10; simp; linarith
  · have := (φ_spec q1 hq1).2; simp only [hg] at this; simp; linarith

end MFIrrevFix

theorem solution (L U : Fin 2 → ℝ) (hLU : ∀ j, L j ≤ U j)
    (R : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hcont : ContinuousOn R (Set.Icc L U)) (hmaps : ∀ Q ∈ Set.Icc L U, R Q ∈ Set.Icc L U)
    (hanti : ∀ Q Q', Q ∈ Set.Icc L U → Q' ∈ Set.Icc L U → Q ≤ Q' → R Q' ≤ R Q) :
    ∃ Q ∈ Set.Icc L U, R Q = Q :=
  MFIrrevFix.main L U hLU R hcont hmaps hanti
