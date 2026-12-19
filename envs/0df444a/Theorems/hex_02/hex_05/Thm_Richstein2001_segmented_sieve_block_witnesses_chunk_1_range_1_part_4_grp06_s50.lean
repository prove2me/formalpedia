-- Prove2me | Theorems.hex_02.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s50
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s50
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-19T06:43:47.331521+00:00
-- url     : https://prove2.me/theorems/02053005-69bd-543f-9317-bea7c02cf752
-- title:
--   Segmented sieve witnesses, blocks 53224500-53224999 (grp06 link 50 of 80)
-- statement:
--   For every block index $b$ with
--
--   $$
--   53224500\le b<53225000,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: link 50 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06` (blocks 53200000 to 53239999); the links tile that range end to end. It is itself split into 25 contiguous chunks of 20 blocks (`Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_kKKKK`, K = 1226..1250).
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s50 (b : Nat) (hb : b < 400000001)
    (hlo : 53224500 <= b) (hhi : b < 53225000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
