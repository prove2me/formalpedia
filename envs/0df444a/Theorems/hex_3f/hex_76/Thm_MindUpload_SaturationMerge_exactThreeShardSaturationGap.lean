-- Prove2me | Theorems.hex_3f.hex_76.Thm_MindUpload_SaturationMerge_exactThreeShardSaturationGap
-- name    : MindUpload.SaturationMerge.exactThreeShardSaturationGap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T20:34:37.363153+00:00
-- url     : https://prove2.me/theorems/3f761784-4e99-5074-85b8-c51cf1cf2420
-- title:
--   Exact discrepancy between three-shard merge trees with saturating addition
-- statement:
--   Two independent implementations recompute the same signed shard contributions, but may use different merge trees, applying the same saturating integer arithmetic after each merge. For a nonnegative integer bound $M$, let $C(w)=\max(-M,\min(M,w))$. Consider contributions $x,y,-z$ with $0\le x,y,z\le M$. A merge of two contributions replaces their sum by its clipped value. Prove that the two trees merging opposite signs first agree exactly, and that their common result exceeds the result of merging the two nonnegative values first by
--   $$\min\{z,\max(0,x+y-M)\}.$$
--   In particular, different trees disagree precisely when $z>0$ and $x+y>M$. As a check, for $M=10$, $x=8$, $y=7$, $z=4$ the tree that combines the positive shards first returns $6$, whereas the other trees return $10$. This is a synthetic fixed-point model with an explicit symmetric saturation rule, motivated by independent numerical replay; it does not describe the software's existing integer tasks, modular overflow, or floating-point rounding.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Tactic.Ring

namespace MindUpload.SaturationMerge

theorem exactThreeShardSaturationGap
    (M x y z : ℤ)
    (hx : 0 ≤ x) (hxM : x ≤ M) (hy : 0 ≤ y) (hyM : y ≤ M)
    (hz : 0 ≤ z) (hzM : z ≤ M) :
    let C : ℤ → ℤ := fun w => max (-M) (min M w)
    C (y + C (x-z)) = C (x + C (y-z)) ∧
    C (x + C (y-z)) - C (C (x+y)-z) = min z (max 0 (x+y-M)) := by sorry

end MindUpload.SaturationMerge
