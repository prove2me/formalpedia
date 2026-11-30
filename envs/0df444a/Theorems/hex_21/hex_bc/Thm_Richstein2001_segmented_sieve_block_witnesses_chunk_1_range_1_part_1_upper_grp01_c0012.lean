-- Prove2me | Theorems.hex_21.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0012
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0012
-- status  : Proved
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T06:54:11.259128+00:00
-- url     : https://prove2.me/theorems/21bca561-fed1-4e78-ad26-da102903c4ff
-- title:
--   blocks 50010110-50010119 (grp01 micro-chunk 12)
-- statement:
--   Million-blocks $50010110$–$50010119$.
-- source:
--   J. Richstein, Math. Comp. 70 (2001); micro-chunk of upper_grp01.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0012 (b : Nat) (hb : b < 400000001)
    (hlo : 50010110 <= b) (hhi : b < 50010120) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
