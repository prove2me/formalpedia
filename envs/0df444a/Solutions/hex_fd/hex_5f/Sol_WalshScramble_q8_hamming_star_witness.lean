-- Prove2me | solution 1 for WalshScramble.q8_hamming_star_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:42:06.956487+00:00
-- url     : https://prove2.me/submissions/93d39c29-ffb1-4893-b74e-236dbbabc650

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution : checkQ8HammingCode = true := by decide
