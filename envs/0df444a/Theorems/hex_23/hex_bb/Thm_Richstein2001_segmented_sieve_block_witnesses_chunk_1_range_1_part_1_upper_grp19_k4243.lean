-- Prove2me | Theorems.hex_23.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4243
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4243
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-08T22:13:15.240005+00:00
-- url     : https://prove2.me/theorems/23bb1591-7e71-57ab-8bb6-f8d6e452a543
-- title:
--   Segmented sieve witnesses, blocks 50943420-50943429 (grp19 chunk 4243 of 4950)
-- statement:
--   For every block index $b$ with
--
--   $$
--   50943420\le b<50943430,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 43 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s85` (blocks 50943000 to 50943499), which is link 85 of 99 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19` (blocks 50901000 to 50950499); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s85`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k4243 (b : Nat) (hb : b < 400000001)
    (hlo : 50943420 <= b) (hhi : b < 50943430) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
