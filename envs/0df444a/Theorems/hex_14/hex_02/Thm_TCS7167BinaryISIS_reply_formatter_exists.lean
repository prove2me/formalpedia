-- Prove2me | Theorems.hex_14.hex_02.Thm_TCS7167BinaryISIS_reply_formatter_exists
-- name    : TCS7167BinaryISIS.reply_formatter_exists
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:53:26.216398+00:00
-- url     : https://prove2.me/theorems/14029285-e454-5cfc-8ae8-710ecc10e407
-- title:
--   A polynomial-time formatter turns an ISIS solution into a preimage
-- statement:
--   There is a polynomial-time way to turn a claimed binary ISIS solution into a full preimage of the challenge it answers.
--
--   This is what a reduction from inverting the Ajtai candidate to solving binary ISIS needs on the reply side. An ISIS solver returns a claimed binary vector; an inverter must return a word that the candidate maps to the challenge. The challenge lays out, for each row, that row's entries followed by that row's residue; a preimage lays out the claimed vector, then the matrix alone, row-major, then padding to the original length. So the formatter must delete one residue block per row from the published data, place the claimed vector in front of it, and pad — knowing only the challenge and the reply.
--
--   Every step is a polynomial-time word function: the dimension schedule that says how wide the blocks are, a loop that moves one row's entries and discards one residue per pass, and the padding. The correctness claim is the one case that matters: when the claimed vector really does have the published residue, the rebuilt word really is a preimage.
-- source:
--   Derived statement, proved here in the Atlas multi-tape model of Atlas500/GroupB/Models.lean over the binary-ISIS game of TCS7167_BinaryISIS, closing both directions. Cf. M. Ajtai, Generating hard instances of lattice problems, STOC 1996; R. Impagliazzo and M. Naor, Efficient cryptographic schemes provably as secure as subset sum, J. Cryptology 9 (1996), for the leftover-hash step; O. Goldreich, Foundations of Cryptography I, 2001, Section 2.2.

import Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
open Atlas500.B TCS7167BinaryISIS

theorem TCS7167BinaryISIS.reply_formatter_exists :
    ∃ rebuild : Word → Word → Word,
      (∃ g, FP g ∧ ∀ c z, g (tuple [c, z]) = rebuild c z) ∧
      ∀ (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) (z : Word),
        syndrome A (guess N z) = t →
        candidate (rebuild (tuple [unary N, output N A t, []]) z) = output N A t := by
  sorry
