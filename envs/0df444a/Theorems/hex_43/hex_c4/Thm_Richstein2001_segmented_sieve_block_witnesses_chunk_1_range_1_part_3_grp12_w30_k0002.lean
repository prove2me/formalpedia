-- Prove2me | Theorems.hex_43.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w30_k0002
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w30_k0002
-- status  : Open
-- author  : @Nickrobbins95
-- created : 2026-12-12T19:06:47.600581+00:00
-- url     : https://prove2.me/theorems/43c4eefb-257a-5f43-80ec-b4fa783ad28a
-- title:
--   Segmented sieve witnesses, blocks 52440030-52440059 (30-block piece)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52440030\le b<52440060,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: one contiguous piece of 30 blocks (blocks 52440030 to 52440059) of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3` (blocks 52000000 to 52999999). It is piece 2 of the tiling of blocks 52440000 to 52479999 by consecutive pieces of 30 blocks; pieces of this kind, placed end to end, cover the parent's range.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w30_k0002 (b : Nat) (hb : b < 400000001)
    (hlo : 52440030 <= b) (hhi : b < 52440060) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
