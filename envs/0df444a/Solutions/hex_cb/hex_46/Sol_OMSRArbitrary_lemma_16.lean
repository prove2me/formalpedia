-- Prove2me | solution 1 for OMSRArbitrary.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:23:22.960899+00:00
-- url     : https://prove2.me/submissions/56aca1a6-b50a-453e-bba4-0f6b50b95ac6

import Mathlib
import Definitions.hex_1b.hex_f5.Def_OMSRArbitrary_PerResource
import Definitions.hex_e4.hex_1c.Def_OMSRArbitrary_Releases

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds bestOf Outcome bit)
noncomputable section

namespace OMSRArbitrary.Dev.Core


variable {n m : ℕ}


theorem pgAvail_succ_eq (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) (t : ℕ) (h : s ≤ t ∧ t < m) :
    pgAvail D g u S s ω (t + 1) =
      (match pgChoice D g u (pgAvail D g u S s ω t) ⟨t, h.2⟩ with
        | some k => if bit D ω (k, ⟨t, h.2⟩) then (pgAvail D g u S s ω t).erase k
            else pgAvail D g u S s ω t
        | none => pgAvail D g u S s ω t) := by
  simp only [pgAvail, dif_pos h]; rfl

theorem pgAvail_succ_eq' (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n))
    (s : ℕ) (ω : Outcome D) (t : ℕ) (h : ¬ (s ≤ t ∧ t < m)) :
    pgAvail D g u S s ω (t + 1) = pgAvail D g u S s ω t := by
  simp only [pgAvail, dif_neg h]


theorem bit_corr_congr (D : Instance n m) {z z' : Seeds m} (k : Fin n) (t : Fin m)
    (h : z t = z' t) : bit D (corrOutcome D z) (k, t) = bit D (corrOutcome D z') (k, t) := by
  unfold bit corrOutcome
  split_ifs <;> simp [h]

theorem pgAvail_congr (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n)) (s : ℕ)
    {z z' : Seeds m} :
    ∀ T, (∀ t : Fin m, t.val < T → z t = z' t) →
      pgAvail D g u S s (corrOutcome D z) T = pgAvail D g u S s (corrOutcome D z') T := by
  intro T
  induction T with
  | zero => intro _; rfl
  | succ T ih =>
    intro hz
    have ih' := ih (fun t ht => hz t (by omega))
    by_cases h : s ≤ T ∧ T < m
    · rw [pgAvail_succ_eq D g u S s _ T h, pgAvail_succ_eq D g u S s _ T h, ih']
      rcases pgChoice D g u (pgAvail D g u S s (corrOutcome D z') T) ⟨T, h.2⟩ with _ | k
      · rfl
      · simp only
        rw [bit_corr_congr D k ⟨T, h.2⟩ (hz ⟨T, h.2⟩ (by simp))]
    · rw [pgAvail_succ_eq' D g u S s _ T h, pgAvail_succ_eq' D g u S s _ T h, ih']

theorem pgProbe_congr (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n)) (s : ℕ)
    {z z' : Seeds m} (τ : Fin m) (hz : ∀ t : Fin m, t < τ → z t = z' t) :
    pgProbe D g u S s (corrOutcome D z) τ = pgProbe D g u S s (corrOutcome D z') τ := by
  unfold pgProbe
  rw [pgAvail_congr D g u S s τ.val (fun t ht => hz t ht)]

theorem bestAlt_congr (D : Instance n m) (g : ℝ → ℝ) (u : Seeds n) (S : Finset (Fin n)) (s : ℕ)
    (i : Fin n) {z z' : Seeds m} (τ : Fin m) (hz : ∀ t : Fin m, t < τ → z t = z' t) :
    bestAlt D g u S s (corrOutcome D z) i τ = bestAlt D g u S s (corrOutcome D z') i τ := by
  unfold bestAlt
  rw [pgAvail_congr D g u S s τ.val (fun t ht => hz t ht)]

end OMSRArbitrary.Dev.Core
end
end

section
open scoped BigOperators
open MeasureTheory
open StochasticRewardMatching.Decomposable (Instance Seeds unitSeeds)
noncomputable section

namespace OMSRArbitrary

theorem chk_lemma_16 {n m : ℕ} (D : Instance n m) (hr : ∀ k, 0 < D.reward k)
    (hp : ∀ e ∈ D.edges, 0 < D.probability e)
    (g : ℝ → ℝ) (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_maps : Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 1)) (hg_one : g 1 < 1)
    (u : Seeds n) (hu : unitSeeds u) (i : Fin n) (τ : Fin m) :
    (∀ z z' : Seeds m, (∀ t : Fin m, t < τ → z t = z' t) →
      (relCond1 D g u i z τ ↔ relCond1 D g u i z' τ) ∧
        bestAlt D g u Finset.univ 0 (corrOutcome D z) i τ =
          bestAlt D g u Finset.univ 0 (corrOutcome D z') i τ ∧
        (bestAlt D g u Finset.univ 0 (corrOutcome D z) i τ).map (fun J => D.probability (J, τ)) =
          (bestAlt D g u Finset.univ 0 (corrOutcome D z') i τ).map
            (fun J => D.probability (J, τ))) ∧
    (∀ z z' : Seeds m, (∀ t : Fin m, t ≠ τ → z t = z' t) →
      (relCond2 D g u i z τ ↔ relCond2 D g u i z' τ)) ∧
    (∀ z z' : Seeds m, (∀ t : Fin m, t ≠ τ → z t = z' t) →
      (IsReleaseArrival D g u i z τ ↔ IsReleaseArrival D g u i z' τ)) := by
  have h1 : ∀ z z' : Seeds m, (∀ t : Fin m, t < τ → z t = z' t) →
      (relCond1 D g u i z τ ↔ relCond1 D g u i z' τ) := by
    intro z z' hz
    unfold relCond1
    rw [Dev.Core.pgProbe_congr D g u Finset.univ 0 τ hz, Dev.Core.bestAlt_congr D g u Finset.univ 0 i τ hz]
  have h2 : ∀ z z' : Seeds m, (∀ t : Fin m, t ≠ τ → z t = z' t) →
      (relCond2 D g u i z τ ↔ relCond2 D g u i z' τ) := by
    intro z z' hz
    have hup : Function.update z τ 0 = Function.update z' τ 0 := by
      funext x
      by_cases hx : x = τ
      · subst hx; simp
      · simp [Function.update_of_ne hx, hz x hx]
    unfold relCond2
    rw [hup]
    constructor
    · intro H t ht1 ht2 ht3
      exact H t ht1 ht2 (by rw [hz t (ne_of_gt ht1)]; exact ht3)
    · intro H t ht1 ht2 ht3
      exact H t ht1 ht2 (by rw [← hz t (ne_of_gt ht1)]; exact ht3)
  refine ⟨fun z z' hz => ⟨h1 z z' hz, Dev.Core.bestAlt_congr D g u Finset.univ 0 i τ hz, ?_⟩, h2, ?_⟩
  · rw [Dev.Core.bestAlt_congr D g u Finset.univ 0 i τ hz]
  · intro z z' hz
    unfold IsReleaseArrival
    rw [h1 z z' (fun t ht => hz t (ne_of_lt ht)), h2 z z' hz]

end OMSRArbitrary
end
end

theorem solution : type_of% @OMSRArbitrary.chk_lemma_16 := @OMSRArbitrary.chk_lemma_16
