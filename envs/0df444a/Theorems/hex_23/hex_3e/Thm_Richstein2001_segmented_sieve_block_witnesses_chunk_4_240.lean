-- Prove2me | Theorems.hex_23.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_240
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_4_240
-- status  : Open
-- author  : @Eyal1990
-- created : 2026-09-25T21:40:16.859342+00:00
-- url     : https://prove2.me/theorems/233e239f-5994-4809-a28c-1e8c94ca7a84
-- title:
--   Segmented sieve witnesses, block range 240000000-249999999
-- statement:
--   For each block index b in [240000000,250000000), every even integer in the corresponding block interval has a representation as a prime p no larger than 5569 plus a sieve survivor q in the specified interval.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749; finite segmented sieve witness computation, block range 240000000-249999999.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001

theorem segmented_sieve_block_witnesses_chunk_4_240 (b : Nat) (hb : b < 400000001)
    (hlo : 240000000 <= b) (hhi : b < 250000000) :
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
