-- Prove2me | Theorems.hex_29.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_warzone_all
-- name    : Richstein2001.segmented_sieve_block_witnesses_warzone_all
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-16T14:39:27.891583+00:00
-- url     : https://prove2.me/theorems/29a975ee-e66a-5fbf-91f0-5b7a4634e9ad
-- title:
--   Richstein 2001 segmented sieve parent (blocks 52999000-52999499, 20 warzones)
-- statement:
--   Union of 20 warzones covering b in [52999000,52999500); reduced by sketch to the 20 warzone nodes.
-- source:
--   Richstein, On the density of Goldbach numbers, Acta Arith. 2001, blockwise segmented sieve witness; formalised on prove2me

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_block_witnesses_warzone_all
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999000 <= b) (hhi : b < 52999500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
