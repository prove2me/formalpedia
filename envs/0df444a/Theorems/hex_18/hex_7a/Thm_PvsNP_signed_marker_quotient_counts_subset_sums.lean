-- Prove2me | Theorems.hex_18.hex_7a.Thm_PvsNP_signed_marker_quotient_counts_subset_sums
-- name    : PvsNP.signed_marker_quotient_counts_subset_sums
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:20:30.157614+00:00
-- url     : https://prove2.me/theorems/187ad9bc-6a1a-5061-96be-8f0c4a14f280
-- title:
--   Division of a marker-read count recovers exact subset-sum multiplicity
-- statement:
--   From an integer position, the walk for a list beginning with weight w runs the shorter walk, moves w cells right, runs the shorter walk again, and moves w cells left. The walk for the empty list stays stationary for D ticks. Prefix the full walk with T left moves and start at zero. Count zero reads before all ticks. If D exceeds the total number of nonstationary ticks, then the integer quotient of that count by D is the number of subsets whose weights sum to T, with separate positions in the list counted separately.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.signed_marker_quotient_counts_subset_sums (dwell : ℕ) (weights : List ℕ) (target : ℕ) :
    let travel := weights.foldr (fun w moves => moves + w + moves + w) 0
    let walk := weights.foldr
      (fun w (rest : List ℤ) => rest ++ List.replicate w 1 ++ rest ++ List.replicate w (-1))
      (List.replicate dwell 0)
    let sums := weights.foldr
      (fun (w : ℕ) (rest : List ℤ) => rest ++ rest.map (fun s => (w : ℤ) + s)) [0]
    let moves := List.replicate target (-1) ++ walk
    target + travel < dwell →
      ((moves.scanl (· + ·) 0).dropLast).count 0 / dwell = sums.count (target : ℤ) := by sorry
