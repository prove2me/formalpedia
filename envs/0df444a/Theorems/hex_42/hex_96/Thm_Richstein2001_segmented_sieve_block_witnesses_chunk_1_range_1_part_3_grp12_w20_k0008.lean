-- Prove2me | Theorems.hex_42.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0008
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0008
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-12T18:49:47.153235+00:00
-- url     : https://prove2.me/theorems/42969abb-d5b2-5bff-9dab-39b5ec385b38
-- title:
--   Segmented sieve witnesses, blocks 52440140-52440159 (20-block piece)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52440140\le b<52440160,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: one contiguous piece of 20 blocks (blocks 52440140 to 52440159) of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3` (blocks 52000000 to 52999999). It is piece 8 of the tiling of blocks 52440000 to 52479999 by consecutive pieces of 20 blocks; pieces of this kind, placed end to end, cover the parent's range.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0008 (b : Nat) (hb : b < 400000001)
    (hlo : 52440140 <= b) (hhi : b < 52440160) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
