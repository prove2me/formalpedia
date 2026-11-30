-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.minimal_rooted_min_cut_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:54:37.199134+00:00
-- url     : https://prove2.me/submissions/5501e5e3-5c36-40f5-bbb2-c8c0d9822d82

import Mathlib
import Theorems.hex_6e.hex_88.Thm_DirectedGlobalMincut_Sampling_rooted_min_cuts_lattice

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) (hS : IsRootedMinimum G w r S) :
    (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ↔
      ∀ v ∈ S, ∀ S', IsRootedMinimum G w r S' → v ∈ S' → S ⊆ S' := by
  constructor
  · intro hmin v hv S' hS' hv'
    have hne : (S ∩ S').Nonempty := ⟨v, Finset.mem_inter.2 ⟨hv, hv'⟩⟩
    have h := (rooted_min_cuts_lattice G r w hw S S' hS hS' hne).1
    have := hmin _ h Finset.inter_subset_left
    rw [← this]; exact Finset.inter_subset_right
  · intro h S' hS' hsub
    obtain ⟨u, hu⟩ := hS'.1.1
    exact Finset.Subset.antisymm hsub (h u (hsub hu) S' hS' hu)
