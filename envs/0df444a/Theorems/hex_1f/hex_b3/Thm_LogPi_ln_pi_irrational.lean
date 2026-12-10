-- Prove2me | Theorems.hex_1f.hex_b3.Thm_LogPi_ln_pi_irrational
-- name    : LogPi.ln_pi_irrational
-- status  : Open
-- author  : @LG
-- created : 2026-12-10T19:24:48.937914+00:00
-- url     : https://prove2.me/theorems/1fb3ce60-5db7-5480-aae1-d9486df24898
-- title:
--   Goal — irrationality of ln π
-- statement:
--   The conjecture that the natural logarithm of $\pi$ is irrational: $\ln\pi\notin\mathbb{Q}$. This is an open problem in transcendental number theory; it is not known unconditionally whether $\ln\pi$ is irrational. The mission's goal, to be proved or disproved.
-- source:
--   https://mathoverflow.net/questions/253070 ; https://en.wikipedia.org/wiki/Schanuel%27s_conjecture

import Mathlib

namespace LogPi
theorem ln_pi_irrational : Irrational (Real.log Real.pi) := by sorry
end LogPi
