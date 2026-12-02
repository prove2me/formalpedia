-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.between_min_max_mem_oneVisited
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:34:30.220256+00:00
-- url     : https://prove2.me/submissions/c36a0868-c9da-4203-8b85-c7bf882172a1

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_02.hex_f1.Thm_SquareMaximality_ClosedWalk_onePosition_takeOne
import Theorems.hex_68.hex_35.Thm_SquareMaximality_ClosedWalk_oneEndpoint_takeOne
import Theorems.hex_3c.hex_42.Thm_SquareMaximality_ClosedWalk_exists_hit_of_nonneg_of_le_endpoint


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hlo : (oneVisited γ).min' (oneVisited_nonempty γ) ≤ k)
    (hhi : k ≤ (oneVisited γ).max' (oneVisited_nonempty γ)) :
    k ∈ oneVisited γ := by
  by_cases hk : 0 ≤ k
  · have hmaxmem := Finset.max'_mem (oneVisited γ) (oneVisited_nonempty γ)
    rcases mem_oneVisited.mp hmaxmem with ⟨t, ht, hpos⟩
    have hend : oneEndpoint (takeOne γ ht) =
        (oneVisited γ).max' (oneVisited_nonempty γ) := by
      rw [oneEndpoint_takeOne, hpos]
    have hle : k ≤ oneEndpoint (takeOne γ ht) := by rwa [hend]
    rcases exists_hit_of_nonneg_of_le_endpoint (takeOne γ ht) k hk hle with
      ⟨u, hu, huhit⟩
    apply mem_oneVisited.mpr
    refine ⟨u, hu.trans ht, ?_⟩
    rw [← huhit, onePosition_takeOne γ ht hu]
  · have hmink : 0 ≤ -k := by omega
    have hminmem := Finset.min'_mem (oneVisited γ) (oneVisited_nonempty γ)
    rcases mem_oneVisited.mp hminmem with ⟨t, ht, hpos⟩
    have hend : oneEndpoint (takeOne (negateOne γ) ht) =
        -(oneVisited γ).min' (oneVisited_nonempty γ) := by
      rw [oneEndpoint_takeOne, onePosition_negateOne, hpos]
    have hle : -k ≤ oneEndpoint (takeOne (negateOne γ) ht) := by
      rw [hend]
      omega
    rcases exists_hit_of_nonneg_of_le_endpoint (takeOne (negateOne γ) ht) (-k) hmink hle with
      ⟨u, hu, huhit⟩
    apply mem_oneVisited.mpr
    refine ⟨u, hu.trans ht, ?_⟩
    rw [onePosition_takeOne (negateOne γ) ht hu, onePosition_negateOne] at huhit
    omega
end SquareMaximality.ClosedWalk
