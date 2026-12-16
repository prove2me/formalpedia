-- Prove2me | Theorems.hex_06.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0372
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0372
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T07:11:48.725507+00:00
-- url     : https://prove2.me/theorems/06c9a829-6524-5821-a3b9-79b1f796765a
-- title:
--   Segmented sieve witnesses, blocks 52807420-52807439 (grp21 chunk 372 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52807420\le b<52807440,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 22 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s15` (blocks 52807000 to 52807499), which is link 15 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21` (blocks 52800000 to 52839999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_s15`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp21_k0372 (b : Nat) (hb : b < 400000001)
    (hlo : 52807420 <= b) (hhi : b < 52807440) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
