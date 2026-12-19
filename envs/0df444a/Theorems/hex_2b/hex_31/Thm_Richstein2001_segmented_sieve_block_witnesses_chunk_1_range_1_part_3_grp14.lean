-- Prove2me | Theorems.hex_2b.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-16T00:31:34.477213+00:00
-- url     : https://prove2.me/theorems/2b3124bd-5ae0-5248-8e28-7e1de56202c7
-- title:
--   Segmented sieve witnesses, blocks 52520000-52559999 (part_3 grp 14 of 25)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52520000\le b<52560000,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: grp 14 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3` (blocks 52000000 to 52999999); the grps tile that range end to end. It is itself split into 80 contiguous links of 500 blocks (`Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_sSS`, SS = 01..80).
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14 (b : Nat) (hb : b < 400000001)
    (hlo : 52520000 <= b) (hhi : b < 52560000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
