-- Prove2me | Theorems.hex_16.hex_7a.Thm_PvsNP_used_bucket_pattern_count
-- name    : PvsNP.used_bucket_pattern_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:33:55.451348+00:00
-- url     : https://prove2.me/theorems/167af834-a640-4607-836d-ef2d14411635
-- title:
--   The number of label patterns lifted from used buckets is a power of two
-- statement:
--   Assign a Boolean color to each used bucket and copy it to every index in that bucket. The number of distinct index-label patterns is two to the power of the number of used buckets.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.used_bucket_pattern_count {Index Bucket : Type}
    [Fintype Index] [DecidableEq Bucket] [DecidableEq Index]
    (bucket : Index → Bucket) :
    let used := (Finset.univ : Finset Index).image bucket
    let lift := fun colors : used → Bool => fun i : Index =>
      colors ⟨bucket i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    ((Finset.univ : Finset (used → Bool)).image lift).card = 2 ^ used.card := by sorry
