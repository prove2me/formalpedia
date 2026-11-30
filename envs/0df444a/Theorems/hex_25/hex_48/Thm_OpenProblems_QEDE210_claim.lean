-- Prove2me | Theorems.hex_25.hex_48.Thm_OpenProblems_QEDE210_claim
-- name    : OpenProblems.QEDE210.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T09:44:48.557094+00:00
-- url     : https://prove2.me/theorems/2548b553-6d0b-5c63-b6bc-c8d0d6152877
-- title:
--   Thue-Morse along fourth powers
-- statement:
--   Let $s_2(m)$ be the binary digit sum. Prove $\lim_{N\to\infty}\frac1N\#\{0\le n<N:\ s_2(n^4)\equiv0\pmod 2\}=\tfrac12$, equivalently $\sum_{n<N}(-1)^{s_2(n^4)}=o(N)$. (Natural strengthening: the same for $n^k$ for every $k\ge4$.)
-- source:
--   QED open problem QED-E210, https://floration.github.io/QED/#QED-E210

import Mathlib
import Definitions.hex_5f.hex_15.Def_QED_E210

namespace OpenProblems.QEDE210
theorem claim : Claim := by sorry
end OpenProblems.QEDE210
