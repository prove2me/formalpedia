-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.rooted_min_cuts_no_crossing_arcs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:06:52.559988+00:00
-- url     : https://prove2.me/submissions/c5602de7-422b-48d6-83dd-7b19b4475fe1

import Mathlib
import Theorems.hex_e8.hex_b8.Thm_DirectedGlobalMincut_Sampling_in_cut_submodular_identity
import Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (A B : Finset (Fin n)) (hA : IsRootedMinimum G w r A) (hB : IsRootedMinimum G w r B)
    (hne : (A ∩ B).Nonempty) :
    ∀ e ∈ G.arcs, ((G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)) → w e = 0 := by
  have hid := in_cut_submodular_identity G w A B
  obtain ⟨hI, hU⟩ := rooted_min_cuts_lattice G r w hw A B hA hB hne
  have h1 : cutWeight G w A ≤ cutWeight G w (A ∩ B) := hA.2 _ hI.1
  have h2 : cutWeight G w B ≤ cutWeight G w (A ∪ B) := hB.2 _ hU.1
  have hz : ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e = 0 := by
    have hnn : 0 ≤ ∑ e ∈ G.arcs.filter (fun e => (G.tail e ∈ A \ B ∧ G.head e ∈ B \ A) ∨
      (G.tail e ∈ B \ A ∧ G.head e ∈ A \ B)), w e := Finset.sum_nonneg fun e _ => hw e
    linarith
  intro e he hc
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hw e)).1 hz e
    (Finset.mem_filter.2 ⟨he, hc⟩)
