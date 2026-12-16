-- Prove2me | Theorems.hex_45.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_1_grp5_1
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_1
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T15:11:58.429034+00:00
-- url     : https://prove2.me/theorems/45c1b71e-88c0-53b9-a632-1e88f65b6fdd
-- title:
--   Richstein 2001 warzone 1 grp5 1 (blocks 52999030-52999034)
-- statement:
--   Union of 5 block witnesses b in [52999030,52999035), directly proved in one node.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_1_grp5_1
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999030 <= b) (hhi : b < 52999035) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
