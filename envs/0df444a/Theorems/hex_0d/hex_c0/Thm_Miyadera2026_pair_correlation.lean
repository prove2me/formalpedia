-- Prove2me | Theorems.hex_0d.hex_c0.Thm_Miyadera2026_pair_correlation
-- name    : Miyadera2026.pair_correlation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:59:43.509784+00:00
-- url     : https://prove2.me/theorems/0dc0c08c-1232-5b4f-b0c7-c13a32eb61f6
-- title:
--   Proposition 3.2: pair correlations by a transfer matrix
-- statement:
--   For questions $i\le p$ of a test with $n$ questions, $\sum_{\varepsilon\in A_n}\varepsilon_i\varepsilon_p=2\,(1,1)\,B^{n-1-p}A^{p-i}B^{i}\,e_1$, with $B=\begin{pmatrix}1&1\\1&0\end{pmatrix}$, $A=\begin{pmatrix}-1&-1\\1&0\end{pmatrix}$, $e_1=(1,0)^{\mathsf T}$. Questions are counted from $0$ in Lean: question $i$ below is the paper's question $i+1$.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Proposition 3.2

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem pair_correlation (n : ℕ) (i p : Fin n) (hip : i ≤ p) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε p) =
      2 * (one2 ⬝ᵥ ((matB ^ (n - 1 - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) *ᵥ e1)) := by sorry

end Miyadera2026
