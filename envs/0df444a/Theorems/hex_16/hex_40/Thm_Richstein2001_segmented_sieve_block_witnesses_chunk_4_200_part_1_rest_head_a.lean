-- Prove2me | Theorems.hex_16.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_a
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_a
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-11T04:26:11.533505+00:00
-- url     : https://prove2.me/theorems/16402a58-4129-52a0-9f09-5b421ba69e7e
-- title:
--   Segmented sieve witnesses, blocks 200000010-200000023
-- statement:
--   For each block index $b$ with $200000010\le b<200000024$, every even integer $n$ with $b\cdot 10^6\le n\le (b+1)\cdot 10^6-1$ (and $4\le n\le 4\cdot10^{14}$) can be written as $n=p+q$, where $p$ is a prime with $p\le 5569$ and $q$ is a survivor of the sieve by the primes up to $2\cdot10^7$ on the interval $[b\cdot10^6-5569,\ \min(4\cdot10^{14},(b+1)\cdot10^6-1)]$. This is one of three pieces of the range $[200000010,200000050)$ of Richstein's finite Goldbach verification.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4; finite segmented sieve witness computation, block subrange 200000010-200000023.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001

theorem segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_a (b : Nat) (hb : b < 400000001)
    (hlo : 200000010 <= b) (hhi : b < 200000024) :
    forall n : Nat,
      Membership.mem ((Finset.Icc (max 4 (b * 1000000))
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      (Exists fun p : Nat => And
        (Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p)
        (Exists fun q : Nat => And
          (Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
            (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q)
          (n = p + q))) := by sorry

end Richstein2001
