-- Prove2me | Theorems.hex_25.hex_f7.Thm_OpenProblems_QEDE226_claim
-- name    : OpenProblems.QEDE226.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T08:05:04.796681+00:00
-- url     : https://prove2.me/theorems/25f75ab8-b01e-53d0-8512-5f825f2131db
-- title:
--   Prime Nim losing positions are not automatic
-- statement:
--   Let $L\subseteq\mathbb N$ be defined recursively by $n\in L\iff n-p\notin L$ for every prime $p\le n$ (the P-positions of the subtraction game with subtraction set the primes; $L=\{0,1,9,10,25,34,35,49,\dots\}$, OEIS A025043). Prove that for no integer $k\ge2$ is the characteristic sequence of $L$ $k$-automatic.
-- source:
--   QED open problem QED-E226, https://floration.github.io/QED/#QED-E226

import Mathlib
import Definitions.hex_5f.hex_5a.Def_QED_E226

namespace OpenProblems.QEDE226
theorem claim : Claim := by sorry
end OpenProblems.QEDE226
