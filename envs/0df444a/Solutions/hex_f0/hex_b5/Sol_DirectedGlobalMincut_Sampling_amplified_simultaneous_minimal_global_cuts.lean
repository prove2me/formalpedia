-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.amplified_simultaneous_minimal_global_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:40.258566+00:00
-- url     : https://prove2.me/submissions/bbcf6f87-8d40-4d04-9ab9-3de536775154

import Mathlib
import Theorems.hex_9c.hex_79.Thm_DirectedGlobalMincut_Sampling_one_respect_minimal_global_cuts_sharp
import Theorems.hex_03.hex_83.Thm_DirectedGlobalMincut_Sampling_repetition_amplification

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsMinimumCut G w S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 2 * n ^ 2 ≤ 2 ^ t) (R : ℕ) :
    ∑ x : Fin R → Finset (Fin m),
      (∏ i, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) (x i)).toReal) *
        (if ∀ i, ∃ S, IsMinimumCut G w S ∧
            (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G (x i) S
          then 1 else 0) ≤ (1 / 2) ^ R := by
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  set good : Finset (Fin m) → Prop := fun T => ∀ S, IsMinimumCut G w S →
    (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) → r ∉ S → OneRespects G T S with hgood
  have hfail := one_respect_minimal_global_cuts_sharp G r w hw q κ hκT hκE hq T₀ hT₀ t
  have hsum : ∑ T, (μ T).toReal = 1 := by
    have h1' : ∑ T, μ T = 1 := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact PMF.tsum_coe μ
    rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top μ T), h1', ENNReal.toReal_one]
  have hbound : ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) ≤ 1 / 4 := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Fin.pos r)
    have ht' : (2 : ℝ) * (n : ℝ) ^ 2 ≤ 2 ^ t := by exact_mod_cast ht
    have hp : (0 : ℝ) < 2 ^ t := by positivity
    have e : ((n : ℝ) - 1) / 2 * ((2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 2)) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 / 2 ^ t := by
      rw [inv_pow]; field_simp
    rw [e, div_le_iff₀ hp]
    nlinarith
  have hgoodp : 1 / 2 < ∑ T, (μ T).toReal * (if good T then 1 else 0) := by
    have hsplit : ∑ T, (μ T).toReal * (if good T then 1 else 0) +
        ∑ T, (μ T).toReal * (if ∃ S, IsMinimumCut G w S ∧
          (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G T S
          then 1 else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun T _ => ?_) hsum
      by_cases hg : good T
      · have : ¬ ∃ S, IsMinimumCut G w S ∧
            (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G T S := by
          rintro ⟨S, a, b, c, d⟩; exact d (hg S a b c)
        rw [if_pos hg, if_neg this]; ring
      · have : ∃ S, IsMinimumCut G w S ∧
            (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G T S := by
          simp only [hgood] at hg; push Not at hg
          obtain ⟨S, a, b, c, d⟩ := hg; exact ⟨S, a, b, c, d⟩
        rw [if_neg hg, if_pos this]; ring
    linarith
  have hamp := repetition_amplification μ good (by convert hgoodp) R
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) hamp
  congr 1
  have hiff : (∀ i, ∃ S, IsMinimumCut G w S ∧
      (∀ S', IsMinimumCut G w S' → S' ⊆ S → S' = S) ∧ r ∉ S ∧ ¬ OneRespects G (x i) S) ↔
      ∀ i, ¬ good (x i) := by
    refine forall_congr' fun i => ?_
    simp only [hgood]; push Not
    rfl
  by_cases h : ∀ i, ¬ good (x i)
  · rw [if_pos h, if_pos (hiff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
