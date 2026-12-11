-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T01:29:46.047908+00:00
-- url     : https://prove2.me/submissions/2e5c13c2-5ec6-4392-a56f-d19bdad2d73a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_head
import Theorems.hex_7d.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 200000000 <= b) (hhi : b < 202000000) :
    forall n : Nat,
      Membership.mem ((Finset.Icc (max 4 (b * 1000000))
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      (Exists fun p : Nat => And
        (Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p)
        (Exists fun q : Nat => And
          (Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
            (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q)
          (n = p + q))) := by
  rcases Nat.lt_or_ge b 200000010 with h | h
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_head b hb hlo h
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest b hb h hhi

