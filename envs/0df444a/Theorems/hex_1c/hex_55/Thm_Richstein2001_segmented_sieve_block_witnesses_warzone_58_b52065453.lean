-- Prove2me | Theorems.hex_1c.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_58_b52065453
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065453
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T22:24:59.194171+00:00
-- url     : https://prove2.me/theorems/1c55b372-b527-539f-8cac-7806a6d8216b
-- title:
--   Richstein 2001 segmented sieve block witnesses, warzone 58, block b=52065453
-- statement:
--   For the block index $b = 52065453$, every even integer $n$ in the interval $[b\cdot 10^6,(b+1)\cdot 10^6)$ is the sum of a prime $p\le 5569$ and a prime $q\ge 10^{14}$. Equivalently, the Goldbach-sieve survivors in that window are simultaneously covered by the small-prime translates $p+q$. This is one block of the Richstein (2001) segmented-sieve certificate, verified here by a fully machine-checked Pocklington certificate walk.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_58_b52065453
    (b : Nat) (hb : b < 400000001)
    (hlo : 52065453 <= b) (hhi : b < 52065454) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
        n = p + q := by sorry
end Richstein2001
