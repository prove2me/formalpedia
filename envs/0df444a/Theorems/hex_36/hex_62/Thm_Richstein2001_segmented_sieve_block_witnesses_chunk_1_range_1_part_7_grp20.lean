-- Prove2me | Theorems.hex_36.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_7_grp20
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_7_grp20
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-19T16:38:15.195043+00:00
-- url     : https://prove2.me/theorems/36620614-13d3-53ee-bb16-2d0ba242a66c
-- title:
--   Segmented sieve witnesses, blocks 56760000-56799999 (grp 20 of 25)
-- statement:
--   For every block index $b$ with
--
--   $$
--   56760000\le b<56800000,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le \min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (\x60GoldbachSieve.survivors\x60).
--
--   Role: grp 20 of 25 of \x60Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_7\x60 (blocks 56000000 to 56999999); the grps tile that range end to end. It is itself split into 80 contiguous links of 500 blocks (\x60Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_7_grp20_sSS\x60, SS = 01..80).
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_7`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_7_grp20 (b : Nat) (hb : b < 400000001)
    (hlo : 56760000 <= b) (hhi : b < 56800000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
