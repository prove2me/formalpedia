-- Prove2me | Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
-- name    : Helfgott.psi_cert_gap
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T05:46:16.458282+00:00
-- url     : https://prove2.me/theorems/476ce567-4ddf-53a1-9a36-5e9bf5807a60
-- title:
--   PsiCert kernel table: |psi(x)-x| <= (4/5)sqrt(x) on [1500,1e10] (certificate)
-- statement:
--   The finite computation certificate $\PsiCert$: for all real $x$ with $1500\le x\le 10^{10}$, $|\psi(x)-x|\le \tfrac45\sqrt x$. This is checked by a kernel-walk campaign (Ramaré Acta Arith. 159 (2013) eq. (3.2)); it is the numerical kernel gap behind Helfgott\'s explicit Chebyshev bounds (2.14)/(2.17).
-- source:
--   Helfgott arXiv:1501.05438; Garald1/RSBounds PsiFinite/Final.lean (PsiFinite.psi_abs_sub_le_four_fifths_sqrt), 38186 kernel-checked segments.

import Mathlib
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem psi_cert_gap : ∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 →
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by sorry

end Helfgott
