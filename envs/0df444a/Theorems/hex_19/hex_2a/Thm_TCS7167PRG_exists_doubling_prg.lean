-- Prove2me | Theorems.hex_19.hex_2a.Thm_TCS7167PRG_exists_doubling_prg
-- name    : TCS7167PRG.exists_doubling_prg
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:18:21.123666+00:00
-- url     : https://prove2.me/theorems/192ae328-58c7-5987-950e-eb865c613619
-- title:
--   Existence of a length-doubling generator secure against uniform readout tests
-- statement:
--   There exists one deterministic polynomial-time bit-string function $G$ with $|G(z)|=2|z|$ for every word, including the empty word. For every fixed uniform readout test the absolute difference of its acceptance probabilities in the two experiments is negligible in the seed length. A uniform test gives the framed unary parameter, challenge word, and empty advice to a polynomial-time randomized sampler. It compares two words computed from the challenge, the sampler reply, or a literal by a fixed finite composition of deterministic polynomial-time maps. The same test is used at every input length. The two experiments use a generator output on a uniformly random seed and a uniform word of the same output length. Generator existence is the open premise of the reduction to TCS-7167.
-- source:
--   O. Goldreich, pseudorandom generators survey, p. 8, length-doubling generator to one-way function argument, https://www.wisdom.weizmann.ac.il/~oded/PSX/prg00.pdf#page=8. The readout syntax specializes the distinguishing game to the TCS-7167 Atlas model, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167.

import Definitions.hex_16.hex_80.Def_TCS7167_PRG_Readout

theorem TCS7167PRG.exists_doubling_prg : TCS7167PRG.ExistsDoublingPRG := by sorry
