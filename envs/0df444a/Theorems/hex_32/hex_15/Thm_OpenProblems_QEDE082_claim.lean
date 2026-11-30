-- Prove2me | Theorems.hex_32.hex_15.Thm_OpenProblems_QEDE082_claim
-- name    : OpenProblems.QEDE082.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:53:22.338001+00:00
-- url     : https://prove2.me/theorems/321574f4-d124-45f2-9ede-6514df71b593
-- title:
--   Binary-error LWE with linearly many samples
-- statement:
--   Fix q=q(n) with 2<=q(n)<=poly(n), all of whose prime factors are at most n^{1/2+o(1)} (e.g. q<=sqrt(n), or q a power of 2), and a constant C>1; m=ceil(Cn). Decision binary-error LWE: given (A,b), A uniform in Z_q^{m x n}, b=As+e mod q (s uniform, e uniform in {0,1}^m) or b uniform. Show that for every such C and q either (a) some randomized 2^{o(n)}-time algorithm distinguishes with non-negligible advantage, or (b) the problem is polynomial-time hard assuming standard decision LWE is hard for some standard parameter family (dimension polynomially related to n, poly(n) modulus and samples, discrete Gaussian error of width alpha q' >= 2 sqrt(n')). Known: Arora-Ge solves m ~ n^2 in poly time; Micciancio-Peikert give (b) for m = n(1+O(1/log n)); for q with a prime factor n^{a+o(1)}, a>1/2, (a) follows from reduction mod p + normal form + ePrint 2026/2289.
-- source:
--   QED open problem QED-E082, https://floration.github.io/QED/#QED-E082

import Mathlib
import Definitions.hex_a8.hex_f3.Def_QED_E082

namespace OpenProblems.QEDE082
theorem claim : Claim := by sorry
end OpenProblems.QEDE082
