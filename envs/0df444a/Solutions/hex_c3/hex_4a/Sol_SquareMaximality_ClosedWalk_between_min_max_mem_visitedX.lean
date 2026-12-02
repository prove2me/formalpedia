-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.between_min_max_mem_visitedX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:36:49.520004+00:00
-- url     : https://prove2.me/submissions/03185567-5bd2-4729-8a23-daba1c0d9250

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_da.hex_cc.Thm_SquareMaximality_ClosedWalk_position_takeWord
import Theorems.hex_ed.hex_db.Thm_SquareMaximality_ClosedWalk_total_takeWord
import Theorems.hex_49.hex_0a.Thm_SquareMaximality_ClosedWalk_position_reflectXAt_zero_fst
import Theorems.hex_c6.hex_f5.Thm_SquareMaximality_ClosedWalk_exists_x_hit_of_nonneg_of_le_total


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ)
    (hlo : (visitedX ω).min' (visitedX_nonempty ω) ≤ k)
    (hhi : k ≤ (visitedX ω).max' (visitedX_nonempty ω)) : k ∈ visitedX ω := by
  by_cases hk : 0 ≤ k
  · rcases mem_visitedX.mp (Finset.max'_mem (visitedX ω) (visitedX_nonempty ω)) with
      ⟨t, ht, hpos⟩
    have hle : k ≤ (total (takeWord ω ht)).1 := by rw [total_takeWord, hpos]; exact hhi
    rcases exists_x_hit_of_nonneg_of_le_total (takeWord ω ht) k hk hle with ⟨u, hu, huhit⟩
    exact mem_visitedX.mpr ⟨u, hu.trans ht, (congrArg Prod.fst (position_takeWord ω ht hu)).symm.trans huhit⟩
  · rcases mem_visitedX.mp (Finset.min'_mem (visitedX ω) (visitedX_nonempty ω)) with
      ⟨t, ht, hpos⟩
    have hk' : 0 ≤ -k := by omega
    have hle : -k ≤ (total (takeWord (reflectXAt 0 ω) ht)).1 := by
      rw [total_takeWord, position_reflectXAt_zero_fst, hpos]
      omega
    rcases exists_x_hit_of_nonneg_of_le_total (takeWord (reflectXAt 0 ω) ht) (-k) hk' hle with
      ⟨u, hu, huhit⟩
    apply mem_visitedX.mpr
    refine ⟨u, hu.trans ht, ?_⟩
    have htake := congrArg Prod.fst (position_takeWord (reflectXAt 0 ω) ht hu)
    rw [position_reflectXAt_zero_fst] at htake
    omega
end SquareMaximality.ClosedWalk
