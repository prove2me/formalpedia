-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_2_all_trees_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:18:16.776928+00:00
-- url     : https://prove2.me/submissions/cc5a2a52-1d24-4cbe-ae7c-6b18540b02ce

import Mathlib
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2
import Theorems.hex_87.hex_d8.Thm_DirectedGlobalMincut_Sampling_feasible_projection_iff
import Theorems.hex_d3.hex_59.Thm_DirectedGlobalMincut_Sampling_algorithm_1_distribution
import Theorems.hex_5c.hex_34.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_kernel_iff

open Classical
open DirectedGlobalMincut.Sampling

namespace C42A

variable {n m : ℕ}

theorem kernel_of_alg (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (q h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S)
    (hle : ∀ e, h e ≤ q e) :
    ∃ μ : PMF (Finset (Fin m)), (∀ T' ∈ μ.support, IsTree G r T') ∧
      ∀ e, ∑ T', (μ T').toReal * incidence T' e ≤ (incidence T e + q e) / 2 := by
  obtain ⟨ι, _, p, U, hp0, hp1, hsupp, hmarg⟩ := algorithm_1_distribution G r T hT h h0 htot hcut
  let w : Finset (Fin m) → ℝ := fun S => ∑ i ∈ Finset.univ.filter (fun i => U i = S), p i
  have hw0 : ∀ S, 0 ≤ w S := fun S => Finset.sum_nonneg fun i _ => hp0 i
  have hwsum : ∑ S, w S = 1 := by
    rw [← hp1]; exact Finset.sum_fiberwise Finset.univ U p
  let μ : PMF (Finset (Fin m)) := PMF.ofFintype (fun S => ENNReal.ofReal (w S))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => hw0 S), hwsum, ENNReal.ofReal_one])
  have hμ : ∀ S, (μ S).toReal = w S := fun S => by
    simp [μ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 S)]
  refine ⟨μ, ?_, ?_⟩
  · intro S hS
    rw [PMF.mem_support_iff] at hS
    have hpos : 0 < w S := by
      rcases (hw0 S).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso; apply hS; simp [μ, PMF.ofFintype_apply, ← heq]
    by_contra hne
    have : w S ≤ 0 := Finset.sum_nonpos fun i hi => by
      by_contra hc; push Not at hc
      have ht := (hsupp i hc).1
      rw [(Finset.mem_filter.1 hi).2] at ht
      exact hne ht
    linarith
  · intro e
    simp_rw [hμ]
    have hsw : ∑ S, w S * incidence S e = ∑ i, p i * incidence (U i) e := by
      simp only [w, Finset.sum_mul]
      rw [← Finset.sum_fiberwise Finset.univ U (fun i => p i * incidence (U i) e)]
      apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [hsw, hmarg e]; linarith [hle e]

theorem main (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∀ T, IsTree G r T → ∃ g, FeasibleFlow (warmNetwork G r T q) g := by
  constructor
  · rintro ⟨-, x, hx, hdom⟩ T hT'
    obtain ⟨g, hg, -⟩ := claim_4_2 G r T hT' q x hq hx hdom
    exact ⟨g, hg⟩
  · intro hall
    apply (marginal_contraction_kernel_iff G r q hq hT).2
    have hex : ∀ T, ∃ μ : PMF (Finset (Fin m)), IsTree G r T →
        ((∀ T' ∈ μ.support, IsTree G r T') ∧
          ∀ e, ∑ T', (μ T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) := by
      intro T
      by_cases hT' : IsTree G r T
      · obtain ⟨g, hg⟩ := hall T hT'
        obtain ⟨h0, hle, htot, hcut⟩ := (feasible_projection_iff G r T hT' q hq _).1 ⟨g, hg, rfl⟩
        obtain ⟨μ, hμ⟩ := kernel_of_alg G r T hT' q _ h0 htot hcut hle
        exact ⟨μ, fun _ => hμ⟩
      · exact ⟨PMF.pure T, fun h => absurd h hT'⟩
    choose κ hκ using hex
    exact ⟨κ, fun T hT => (hκ T hT).1, fun T hT => (hκ T hT).2⟩

end C42A

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hT : ∃ T, IsTree G r T) :
    Dominates G r q ↔ ∀ T, IsTree G r T → ∃ g, FeasibleFlow (warmNetwork G r T q) g :=
  C42A.main G r q hq hT
