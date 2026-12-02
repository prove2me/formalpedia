-- Prove2me | Theorems.hex_1a.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3868
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3868
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-02T07:19:38.790567+00:00
-- url     : https://prove2.me/theorems/1a60b537-b827-57c5-ba36-47d8955f9d1c
-- title:
--   Segmented sieve witnesses, blocks 50197170-50197179 (grp04 chunk 3868 of 4950)
-- statement:
--   For every block index $b$ with
--
--   $$
--   50197170\le b<50197180,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 18 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s78` (blocks 50197000 to 50197499), which is link 78 of 99 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04` (blocks 50158500 to 50207999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s78`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k3868 (b : Nat) (hb : b < 400000001)
    (hlo : 50197170 <= b) (hhi : b < 50197180) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
