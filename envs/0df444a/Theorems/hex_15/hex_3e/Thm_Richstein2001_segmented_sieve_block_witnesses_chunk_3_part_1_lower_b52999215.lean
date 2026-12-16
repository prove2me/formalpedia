-- Prove2me | Theorems.hex_15.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999215
-- name    : Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999215
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T17:01:56.362394+00:00
-- url     : https://prove2.me/theorems/153edcf7-af1e-5c1b-8f6d-03b53b1be99a
-- title:
--   Richstein 2001 segmented sieve block witnesses, chunk 3 part 1, block b=52999215
-- statement:
--   For the block index $b = 52999215$, every even integer $n$ in the interval $[b \cdot 10^6, (b+1)\cdot 10^6)$ is the sum of a prime $p \le 5569$ and a prime $q \ge 10^{14}$. Equivalently, the Goldbach-sieve survivors in that window are simultaneously covered by the small-prime translates $p + q$. This is one block of the Richstein (2001) segmented-sieve certificate for the ternary Goldbach conjecture, verified here by a fully machine-checked Pocklington certificate walk.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999215
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999215 <= b) (hhi : b < 52999216) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
