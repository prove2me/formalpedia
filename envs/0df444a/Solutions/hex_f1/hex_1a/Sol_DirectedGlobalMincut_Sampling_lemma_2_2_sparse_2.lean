-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.lemma_2_2_sparse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:39:58.368136+00:00
-- url     : https://prove2.me/submissions/2d0df720-5a35-4bca-bb40-2d2a7c0b624c

import Mathlib
import Theorems.hex_34.hex_e8.Thm_DirectedGlobalMincut_Sampling_algorithm_1_sparse
import Theorems.hex_9b.hex_17.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_subset_cut_polytope

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), k ≤ 2 * (m + 1) ∧
      (∀ i, 0 < c i) ∧ ∑ i, c i = 1 ∧ (∀ i, IsTree G r (U i)) ∧
      ∀ e, ∑ i, c i * incidence (U i) e ≤ (incidence T e + q e) / 2 := by
  obtain ⟨-, x, hx, hxq⟩ := hq
  obtain ⟨h0, htot, hcut⟩ := arborescence_polytope_subset_cut_polytope G r T hT x hx
  obtain ⟨k, p, U, hk, hp0, hp1, hU, hmarg⟩ := algorithm_1_sparse G r T hT x h0 htot hcut
  refine ⟨k, p, U, hk, hp0, hp1, hU, fun e => ?_⟩
  rw [hmarg e]
  linarith [hxq e]
