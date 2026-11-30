-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.tree_one_respects_singletons
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:05:31.801136+00:00
-- url     : https://prove2.me/submissions/a17eb329-2b56-4a5f-9d21-058021ac7556

import Mathlib
import Theorems.hex_bd.hex_63.Thm_DirectedGlobalMincut_Sampling_one_respects_iff_inside_count

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (v : Fin n) (hv : v ≠ r) :
    OneRespects G T {v} ∧ ∀ e ∈ T, ¬ (G.tail e = v ∧ G.head e = v) := by
  have hr : r ∉ ({v} : Finset (Fin n)) := by simpa [eq_comm] using hv
  obtain ⟨hiff, hle⟩ := one_respects_iff_inside_count G r T hT {v} hr
  have h := hle (Finset.singleton_nonempty v)
  rw [Finset.card_singleton] at h
  have h0 : (T.filter (fun f => G.tail f ∈ ({v} : Finset (Fin n)) ∧
      G.head f ∈ ({v} : Finset (Fin n)))).card = 0 := by omega
  refine ⟨hiff.2 (by rw [h0, Finset.card_singleton]), fun e he hloop => ?_⟩
  rw [Finset.card_eq_zero] at h0
  have : e ∈ T.filter (fun f => G.tail f ∈ ({v} : Finset (Fin n)) ∧
      G.head f ∈ ({v} : Finset (Fin n))) :=
    Finset.mem_filter.2 ⟨he, by simp [hloop.1, hloop.2]⟩
  rw [h0] at this
  simp at this
