-- Prove2me | Theorems.hex_27.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1983
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1983
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-17T16:44:29.702754+00:00
-- url     : https://prove2.me/theorems/278eb736-b9b0-5225-890d-f0a79dad1851
-- title:
--   Segmented sieve witnesses, blocks 52799640-52799659 (grp20 chunk 1983 of 2000)
-- statement:
--   For every block index $b$ with
--
--   $$
--   52799640\le b<52799660,
--   $$
--
--   every even integer $n$ with $\max(4,10^6 b)\le n\le \min(4\cdot10^{14},10^6(b+1)-1)$ can be written as $n=p+q$ with $p$ a prime, $2\le p\le 5569$, and $q$ a survivor of the sieve by the primes up to $2\cdot10^7$ on $[10^6 b-5569,\ \min(4\cdot10^{14},10^6(b+1)-1)]$ (`GoldbachSieve.survivors`).
--
--   Role: chunk 8 of 25 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s80` (blocks 52799500 to 52799999), which is link 80 of 80 of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20` (blocks 52760000 to 52799999); the chunks tile the link's range end to end.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_s80`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp20_k1983
    (b : Nat) (hb : b < 400000001)
    (hlo : 52799640 <= b) (hhi : b < 52799660) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
