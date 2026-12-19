-- Prove2me | Theorems.hex_43.hex_f0.Thm_P07_TwentyFourLeaf
-- name    : P07_TwentyFourLeaf
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:29:39.084171+00:00
-- url     : https://prove2.me/theorems/43f01cff-a624-5724-affe-eac8ab048b67
-- title:
--   A 24-leaf parity tree with coordinate deletion computes a specified nine-bit function
-- statement:
--   Write b_i for bit i of x, starting at the least significant bit. Let f be the XOR of b_0, the term (if b_1 then b_3 AND b_4 else b_5 AND b_6), and (b_2 AND b_7 AND b_8). The explicit witness has exactly 24 leaves and evaluates to f(x) for every natural number x below 512. Each query branches on the parity of the current bits selected by its mask q, then passes the word with bit floor(log2 q) deleted to the chosen child. Starting with nine coordinates, every node on both branches has q > 0 and floor(log2 q) strictly below the current coordinate count, which decreases by one at each query.
-- source:
--   P07 explicit witness, LeafWitness.lean: P13B.leaves_eq and P13B.witness_correct, with an additional recursive mask-validity check.

import Definitions.hex_d4.hex_c8.Def_P07_TwentyFourLeafModel

theorem P07_TwentyFourLeaf : P13B.Statement := by sorry
