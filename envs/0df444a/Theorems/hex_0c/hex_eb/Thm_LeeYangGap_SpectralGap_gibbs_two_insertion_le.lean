-- Prove2me | Theorems.hex_0c.hex_eb.Thm_LeeYangGap_SpectralGap_gibbs_two_insertion_le
-- name    : LeeYangGap.SpectralGap.gibbs_two_insertion_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:54.69967+00:00
-- url     : https://prove2.me/theorems/0ceb7862-a047-4a02-9328-b09bdaf159a0
-- title:
--   Hölder bound for two insertions in a Gibbs trace
-- statement:
--   Let $H$ be Hermitian, $A,B$ arbitrary matrices and $0\le s\le\beta$. Then
--   $$\big|\operatorname{Tr}\big(A\,e^{-sH}\,B\,e^{-(\beta-s)H}\big)\big|\le\|A\|\,\|B\|\,\operatorname{Tr}e^{-\beta H},$$
--   with $\|\cdot\|$ the operator norm.
--
--   This is the case of the tracial Hölder inequality (Fact 15) with two insertions and a single positive operator, as used in Eq. (81) of Lemma 16 and in bounding $f_S'$ in Theorem 10.
-- source:
--   Chaithanya Rayudu, Jun Takahashi, Spectral gap of Lee-Yang Hamiltonians, STOC 2027 submission #575, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/575.pdf, Fact 15 / Lemma 16, Eqs. (80)-(81)

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section

namespace LeeYangGap.SpectralGap

theorem gibbs_two_insertion_le {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Operator ι)
    (hH : H.IsHermitian) (A B : Operator ι) (s β : ℝ) (hs : 0 ≤ s) (hsβ : s ≤ β) :
    ‖Matrix.trace (A * mexp ((-s : ℂ) • H) * B * mexp ((-(β - s) : ℂ) • H))‖ ≤
      ‖A‖ * ‖B‖ * (Matrix.trace (mexp ((-β : ℂ) • H))).re := by sorry
end LeeYangGap.SpectralGap
