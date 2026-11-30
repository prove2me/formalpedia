-- Prove2me | Theorems.hex_03.hex_f8.Thm_OpenProblems_QEDM104_claim
-- name    : OpenProblems.QEDM104.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:14.121484+00:00
-- url     : https://prove2.me/theorems/03f8041a-e04e-50aa-b5f3-1dcdbc2fe16c
-- title:
--   An effective bound for the sum-free excess
-- statement:
--   Let $S(N)=\min_{A\subset\mathbb Z\setminus\{0\},\,|A|=N}\max\{|B|:B\subseteq A\text{ sum-free}\}$. Known: $N/3+c\log\log N\le S(N)\le N/3+o(N)$, with the $o(N)$ ineffective. Prove that there is $c>0$ with $S(N)\le N/3+O\big(N/(\log N)^{c}\big)$. Any explicitly quantified $o(N)$ (e.g. $N/(\log\log N)^{c}$) would be partial progress.
-- source:
--   QED open problem QED-M104, https://floration.github.io/QED/#QED-M104

import Mathlib
import Definitions.hex_a1.hex_27.Def_QED_M104

namespace OpenProblems.QEDM104
theorem claim : Claim := by sorry
end OpenProblems.QEDM104
