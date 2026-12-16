-- Prove2me | Theorems.hex_16.hex_d8.Thm_B3Overlap_overlap_bound
-- name    : B3Overlap.overlap_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:20.187956+00:00
-- url     : https://prove2.me/theorems/16d821cd-19cd-5cfb-9602-077d06170bf3
-- title:
--   Overlap bound for sumsets with a B3 set
-- statement:
--   Let $A \subseteq \mathbb{Z}$ be a finite $B_3$ set of size $n$ and $B \subseteq \mathbb{Z}$ a finite set of size $m$, and let $k \ge 1$ be the largest number of points of $B$ in a translate of $A$. Then $|A + B| \ge nm - \binom{m}{2} + (m - k)(k - 1)$ (stated without subtraction of the binomial).
--
--   Source: Rasmus Østergaard, with assistance from ChatGPT, *When is the overlap bound sharp?* (2026). We found no prior statement of these results in the literature; the arguments are elementary, so a folklore version may exist. Follow-up to the B3Rigidity results on Prove2Me: [`B3Rigidity.rigidity`](https://prove2.me/theorems/55d6c1aa-af87-569f-a342-521b2d9c1b97) and [`B3Rigidity.sharp`](https://prove2.me/theorems/596a061c-bbc9-5bf6-82dc-3d3b592888e5); the B3 condition is the same definition, `B3Rigidity.IsB3`.
-- source:
--   Rasmus Østergaard (with assistance from ChatGPT), When is the overlap bound sharp? Translate overlap for B3 sets, 2026

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

open Finset Pointwise

theorem B3Overlap.overlap_bound {A B : Finset ℤ} {k : ℕ} (h : B3Rigidity.IsB3 A) (hm : B3Overlap.MaxOverlap A B k) (hk : 1 ≤ k) :
    #A * #B + (#B - k) * (k - 1) ≤ #(A + B) + B.card.choose 2 := by sorry
