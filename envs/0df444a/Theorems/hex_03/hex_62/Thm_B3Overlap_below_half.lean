-- Prove2me | Theorems.hex_03.hex_62.Thm_B3Overlap_below_half
-- name    : B3Overlap.below_half
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:22.366529+00:00
-- url     : https://prove2.me/theorems/03628e50-f6a3-5d77-a0c3-77cd77ef1064
-- title:
--   Extra gap below half overlap
-- statement:
--   In the setting of `B3Overlap.overlap_bound`, if $2 \le k < m/2$, then $|A + B| \ge nm - \binom{m}{2} + (m - k)(k - 1) + (m - k - 2)$, strictly more than the overlap bound.
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.below_half {A B : Finset ℤ} {k : ℕ} (h : B3Rigidity.IsB3 A) (hm : B3Overlap.MaxOverlap A B k) (hk : 2 ≤ k)
    (hsmall : 2 * k < #B) :
    #A * #B + (#B - k) * (k - 1) + (#B - k - 2) ≤ #(A + B) + B.card.choose 2 := by sorry
