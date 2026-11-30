-- Prove2me | Theorems.hex_0b.hex_d4.Thm_OpenProblems_QEDE125_claim
-- name    : OpenProblems.QEDE125.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:50:37.167474+00:00
-- url     : https://prove2.me/theorems/0bd4644d-5120-44a1-9ab8-46de60602115
-- title:
--   A subcubic bound for reset words
-- statement:
--   For a complete DFA $\mathcal A=(Q,\Sigma,\delta)$ over a finite alphabet $\Sigma$, call $w\in\Sigma^*$ reset if $|\delta(Q,w)|=1$; let $\mathrm{rt}(\mathcal A)$ be the length of a shortest reset word, and $C(n)=\max\{\mathrm{rt}(\mathcal A): |Q|=n,\ \mathcal A\text{ synchronizing},\ \Sigma\text{ finite}\}$ (finite, since $\mathrm{rt}(\mathcal A)<2^n$). Prove $C(n)=o(n^3)$. (Known: $(n-1)^2\le C(n)\le(7/48+15625/798768)\,n^3+o(n^3)\approx0.1654\,n^3$.)
-- source:
--   QED open problem QED-E125, https://floration.github.io/QED/#QED-E125

import Mathlib
import Definitions.hex_93.hex_2e.Def_QED_E125

namespace OpenProblems.QEDE125
theorem claim : Claim := by sorry
end OpenProblems.QEDE125
