-- Prove2me | Theorems.hex_0b.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3422
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3422
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-12-13T18:59:25.920862+00:00
-- url     : https://prove2.me/theorems/0b87e02c-3688-5afb-9cad-fa005ff1532b
-- title:
--   Segmented sieve witnesses, blocks 51674210-51674219 (grp17 chunk 3422 of 4000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   51674210\le b<51674220,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le\min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 22 of 50 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s69` (blocks 51674000 to 51674499), which is link 69 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17` (blocks 51640000 to 51679999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s69`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k3422 (b : Nat) (hb : b < 400000001)
    (hlo : 51674210 <= b) (hhi : b < 51674220) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
