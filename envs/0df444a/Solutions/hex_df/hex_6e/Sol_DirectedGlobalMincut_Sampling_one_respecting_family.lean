-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respecting_family
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:54:55.939057+00:00
-- url     : https://prove2.me/submissions/b145b2b0-6190-4b5e-bdd8-8ac390128501

import Mathlib
import Theorems.hex_68.hex_5a.Thm_DirectedGlobalMincut_Sampling_binary_search_guess
import Theorems.hex_39.hex_97.Thm_DirectedGlobalMincut_Sampling_sparse_marginal_contraction_kernel
import Theorems.hex_19.hex_ac.Thm_DirectedGlobalMincut_Sampling_iterated_marginal_contraction

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 16 * n ≤ 2 ^ t) :
    ∃ F : Finset (Finset (Fin m)), F.card ≤ (2 * (m + 1)) ^ t ∧ (∀ T ∈ F, IsTree G r T) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, w e = lam → ∃ T ∈ F, OneRespects G T S := by
  obtain ⟨-, j, hdom, -, hLle, hlt⟩ := binary_search_guess G r w hw lam hlam hcut hmin
  obtain ⟨κ, hκT, hκE, hcard⟩ := sparse_marginal_contraction_kernel G r _ hdom
  have hit := iterated_marginal_contraction G r _ κ hκT hκE T₀ hT₀ t
  set μ := (fun μ => μ.bind κ)^[t] (PMF.pure T₀) with hμ
  refine ⟨Finset.univ.filter (fun T => μ T ≠ 0), hcard T₀ t, fun T hT => ?_, fun S hS hSeq => ?_⟩
  · exact hit.1 T ((PMF.mem_support_iff _ _).2 (Finset.mem_filter.1 hT).2)
  · have hpos : (0 : ℝ) < (5 / 4 : ℝ) ^ j := by positivity
    have hq : ∑ e ∈ G.enteringArcs S, w e / (5 / 4 : ℝ) ^ j < 4 / 3 := by
      rw [← Finset.sum_div, hSeq, div_lt_iff₀ hpos]
      linarith
    have hP := hit.2.2 S hS hq ht
    by_contra hne
    push Not at hne
    have : ∑ T, (μ T).toReal * (if OneRespects G T S then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro T _
      by_cases h0 : μ T = 0
      · simp [h0]
      · have : ¬ OneRespects G T S := hne T (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
        simp [this]
    linarith
