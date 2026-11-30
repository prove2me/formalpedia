-- Prove2me | Theorems.hex_0d.hex_18.Thm_OpenProblems_QEDM146_claim
-- name    : OpenProblems.QEDM146.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:56:41.663342+00:00
-- url     : https://prove2.me/theorems/0d181adc-5b14-49c9-ba1b-e389a973883b
-- title:
--   Primes with a missing digit in bases 10 and 11 at once
-- statement:
--   Let $\mathcal A=\{n\ge1:\ 9\text{ is not a base-}10\text{ digit of }n\text{ and }10\text{ is not a base-}11\text{ digit of }n\}$. Prove that $\mathcal A$ contains infinitely many primes; more strongly, prove $\#\{p\le x: p\in\mathcal A\}=x^{\gamma+o(1)}$ with $\gamma=\frac{\log 9}{\log 10}+\frac{\log 10}{\log 11}-1\approx0.9145$. Board target (the Lean Claim): infinitude only; the exponent $\gamma$ is conjectural.
-- source:
--   QED open problem QED-M146, https://floration.github.io/QED/#QED-M146

import Mathlib
import Definitions.hex_d4.hex_66.Def_QED_M146

namespace OpenProblems.QEDM146
theorem claim : Claim := by sorry
end OpenProblems.QEDM146
