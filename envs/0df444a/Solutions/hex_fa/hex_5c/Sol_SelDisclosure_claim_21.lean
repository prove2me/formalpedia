-- Prove2me | solution 1 for SelDisclosure.claim_21
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:49:03.022199+00:00
-- url     : https://prove2.me/submissions/3cd1ccf0-0500-47a6-af73-5e235c6a6cc5

import Mathlib
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_a2.hex_97.Def_SelDisclosure_FinHasCredibleInclusiveAnnouncement
open MeasureTheory ProbabilityTheory Filter Topology

open SelDisclosure

noncomputable section

universe u

private abbrev X := PUnit.{u+1}
private abbrev C := X.{u} → ℕ

private def model : Game 2 X.{u} where
  θ := fun j => j.val
  θ_mono := by intro i j h; exact Nat.cast_le.mpr h
  prior := fun j => j.val
  prior_nonneg := by intro j; positivity
  prior_sum := by simp [Fin.sum_univ_two]
  f := fun _ _ => 1
  f_nonneg := by simp
  f_sum := by simp
  g := fun _ => Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => 1)
  g_nonneg := by intro j x; exact Set.indicator_nonneg (by simp) _
  g_support := by intro j x hx; exact Set.indicator_of_notMem hx _
  g_integrable := by
    intro j
    exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  g_total := by
    intro j
    rw [integral_indicator measurableSet_Icc]
    simp

private def law (n : ℕ) : ℝ := if n = 1 then 1 else 0
private def report (c m : C.{u}) : ℝ := if m = c then 1 else 0
private def belief (c : C.{u}) (j : Fin 2) : ℝ := if c = 0 then 1 - j.val else j.val

private theorem counts : countTypes X.{u} 1 = {0, 1} := by
  ext c
  have h : c = fun _ => c PUnit.unit := by ext x; cases x; rfl
  rw [h]
  simp [countTypes, Fintype.mem_piFinset, funext_iff, Finset.mem_range]
  omega

private theorem weight (j : Fin 2) (c : C.{u}) :
    finWeight model law c j = (j.val : ℝ) * finPrior model law c := by
  fin_cases j <;> simp [finPrior, Fin.sum_univ_two, finWeight, model]

private theorem mass : finPrior model law (1 : C.{u}) = 1 := by
  simp [finPrior, Fin.sum_univ_two, finWeight, model, law, Nat.multinomial]

private theorem feasible : IsFinStrategy 1 report.{u} := by
  intro c hc
  refine ⟨fun m => by unfold report; split <;> norm_num, ?_, ?_⟩
  · intro m hm
    have : m = c := by simpa [report] using hm
    exact this.le
  · simp [report, hc]

private theorem beliefs (m : C.{u}) (_ : m ∈ countTypes X 1) : IsBeliefVec (belief m) := by
  by_cases hm : m = 0 <;> simp [IsBeliefVec, belief, hm, Fin.sum_univ_two]
  norm_num

private theorem bayes : FinBayesConsistent model 1 law report.{u} belief := by
  intro m hm hp j
  simp [report, hm] at hp ⊢
  have h : m ≠ 0 := by
    rintro rfl
    simp [finPrior, finWeight, law] at hp
  rw [weight, belief, if_neg h]

private theorem best (c m : C.{u}) (hm : m ≤ c) :
    postMean model.{u} belief m ≤ postMean model.{u} belief c := by
  by_cases hc : c = 0
  · have : m = 0 := by ext x; simpa [hc] using hm x
    rw [this, hc]
  · by_cases hz : m = 0 <;> simp [postMean, model, belief, hz, hc, Fin.sum_univ_two]

private theorem truth : IsTruthLeaning model 1 law report.{u} belief := by
  let e : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have pos (n : ℕ) : 0 < e n := by unfold e; positivity
  have lim : Tendsto e atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨⟨feasible, beliefs, bayes, ?_⟩, fun n _ => e n, fun n _ => e n,
    fun _ => report, fun _ => belief, fun n _ => pos n, ?_, fun _ => lim, fun _ => lim,
    ?_, fun _ _ _ _ => tendsto_const_nhds, fun _ _ _ => tendsto_const_nhds⟩
  · intro c hc m hm m' h'
    have : m = c := by simpa [report] using hm
    subst m
    exact best _ _ h'
  · intro n _
    exact ⟨pos n, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  · intro n
    refine ⟨feasible, beliefs, bayes, report, feasible, ?_, ?_⟩
    · intro c hc m; unfold report; ring
    · intro c hc m hm m' h'
      have : m = c := by simpa [report] using hm
      subst m
      apply add_le_add (best _ _ h')
      split <;> simp [(pos n).le]

private theorem value (c : C.{u}) (hc : c ∈ countTypes X 1) :
    finTypeOutcome model 1 belief c = postMean model.{u} belief c := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨c, ⟨hc, fun _ => le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  exact best _ _ (fun d => by simpa using hm.2 d)

private theorem uniformCounterexample : ¬ (∀ {J : ℕ} {D : Type u} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ) (hσ : IsTruthLeaning G N GN σ β),
    ¬ FinHasCredibleInclusiveAnnouncement G N GN β ∧
    ∀ (σ' : (D → ℕ) → (D → ℕ) → ℝ) (β' : (D → ℕ) → Fin J → ℝ), IsFinPBE G N GN σ' β' →
      (∃ c ∈ countTypes D N, 0 < finPrior G GN c ∧
        finTypeOutcome G N β' c ≠ finTypeOutcome G N β c) →
      FinHasCredibleInclusiveAnnouncement G N GN β') := by
  intro h
  have hl : IsDataCountLaw 1 law := by
    refine ⟨fun n => by unfold law; split <;> simp, ?_, ?_⟩
    · intro n hn; simp [law, hn.ne']
    · norm_num [Finset.sum_range_succ, law]
  apply (h model.{u} 1 le_rfl law hl report belief truth).1
  let A := finAnnouncers model.{u} 1 belief (countTypes X 1) 1
  have all : A = countTypes X 1 := by
    classical
    apply Finset.filter_true_of_mem
    intro c hc
    refine ⟨⟨c, hc, le_rfl⟩, ?_⟩
    rw [value c hc]
    by_cases hz : c = 0 <;> simp [postMean, model, belief, hz, Fin.sum_univ_two]
  refine ⟨countTypes X 1, 1, report, Finset.Subset.refl _, ?_, ?_, ?_, ?_⟩
  · change 0 < ∑ c ∈ A, finPrior model law c
    rw [all, counts, Finset.sum_pair (by simp), mass]
    simp [finPrior, finWeight, law]
  · refine ⟨0, ?_, ?_⟩
    · change 0 ∈ A; rw [all, counts]; simp
    · rw [value 0 (by simp [counts])]; simp [postMean, model, belief, Fin.sum_univ_two]
  · intro c hc
    change c ∈ A at hc
    rw [all] at hc
    refine ⟨(feasible c hc).1, ?_, (feasible c hc).2.2⟩
    intro m hm
    have : m = c := by simpa [report] using hm
    exact ⟨this.symm ▸ hc, this.le⟩
  · intro m hm
    simp only [Fin.sum_univ_two, weight]
    simp [model]

-- Fix the universe for the platform’s closed contradiction check.
theorem solution : ¬ (∀ {J : ℕ} {D : Type} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (hN : 1 ≤ N) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ) (hσ : IsTruthLeaning G N GN σ β),
    ¬ FinHasCredibleInclusiveAnnouncement G N GN β ∧
    ∀ (σ' : (D → ℕ) → (D → ℕ) → ℝ) (β' : (D → ℕ) → Fin J → ℝ), IsFinPBE G N GN σ' β' →
      (∃ c ∈ countTypes D N, 0 < finPrior G GN c ∧
        finTypeOutcome G N β' c ≠ finTypeOutcome G N β c) →
      FinHasCredibleInclusiveAnnouncement G N GN β') :=
  uniformCounterexample.{0}
