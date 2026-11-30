-- Prove2me | Theorems.hex_11.hex_aa.Thm_LeeYangGap_SpectralGap_trace_three_insertion_le
-- name    : LeeYangGap.SpectralGap.trace_three_insertion_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:45.986791+00:00
-- url     : https://prove2.me/theorems/11aab9dc-91c5-462c-8480-e82dafa0e794
-- title:
--   Tracial Hölder inequality for three insertions
-- statement:
--   Let $P$ be positive definite, $A,B,C$ arbitrary matrices and $a,b,c\ge0$ integers. Then
--   $$\big|\operatorname{Tr}\big(A\,P^a\,B\,P^b\,C\,P^c\big)\big|\le\|A\|\,\|B\|\,\|C\|\,\operatorname{Tr}P^{a+b+c},$$
--   with $\|\cdot\|$ the operator norm.
--
--   This is Fact 15 of the source (tracial matrix Hölder inequality) for a single positive operator and three insertions; it controls the Trotter moment comparisons of Appendix B.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Fact 15, Eq. (74)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem trace_three_insertion_le {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Operator ι)
    (hP : P.PosDef) (A B C : Operator ι) (a b c : ℕ) :
    ‖Matrix.trace (A * P ^ a * B * P ^ b * C * P ^ c)‖ ≤
      ‖A‖ * ‖B‖ * ‖C‖ * (Matrix.trace (P ^ (a + b + c))).re := by sorry
end LeeYangGap.SpectralGap
