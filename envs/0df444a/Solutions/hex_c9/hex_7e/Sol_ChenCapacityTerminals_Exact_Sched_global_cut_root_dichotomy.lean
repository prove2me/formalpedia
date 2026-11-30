-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.global_cut_root_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:50.888971+00:00
-- url     : https://prove2.me/submissions/d2eef5e3-7fad-4d05-aa76-5283890f3ae8

import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (X : Finset ℕ)
    (hX : GlobalSide G X) :
    -- every directed cut has its sink side excluding r in G ...
    RootSide G r X ∨
    -- ... or its complementary sink side excluding r in the reversal, with the same value
    (RootSide (reverseNetwork G) r (G.vertices \ X) ∧
      cut (reverseNetwork G) (G.vertices \ X) = cut G X) := by
  obtain ⟨hXV, hne, hneV⟩ := hX
  by_cases hrX : r ∈ X
  · right
    refine ⟨⟨sdiff_subset, ?_, fun h => (mem_sdiff.1 h).2 hrX⟩, ?_⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact hneV (Finset.Subset.antisymm hXV h)
    · rw [reverse_cut_complement G hV, Finset.sdiff_sdiff_eq_self hXV]
  · left
    exact ⟨hXV, hne, hrX⟩
