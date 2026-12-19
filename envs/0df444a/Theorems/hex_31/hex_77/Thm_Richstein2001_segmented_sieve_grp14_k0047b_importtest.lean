-- Prove2me | Theorems.hex_31.hex_77.Thm_Richstein2001_segmented_sieve_grp14_k0047b_importtest
-- name    : Richstein2001.segmented_sieve_grp14_k0047b_importtest
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-19T03:55:38.833704+00:00
-- url     : https://prove2.me/theorems/3177d51c-2885-59af-924e-a0073da935ba
-- title:
--   IMPORT TEST grp14 k0047b — framework extracted
-- statement:
--   Temporary import-mechanism test: same statement as grp14 k0047b, solution imports the extracted RSFrame definition and carries only block parameters.
-- source:
--   J. Richstein, Verifying the Goldbach conjecture up to 4e14, Math. Comp. 70 (2001), 1745-1749, https://doi.org/10.1090/S0025-5718-00-01290-4, Section 2 (the segmented sieve: every even n in a block is p + q with p a small prime and q a sieve survivor); contiguous block-range subgoal of the parent `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp14_s01`

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity

namespace Richstein2001
theorem segmented_sieve_grp14_k0047b_importtest
    (b : Nat) (hb : b < 400000001)
    (hlo : 52520920 <= b) (hhi : b < 52520940) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by sorry
end Richstein2001
