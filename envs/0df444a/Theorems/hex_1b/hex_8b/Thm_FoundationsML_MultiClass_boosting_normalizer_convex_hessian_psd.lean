-- Prove2me | Theorems.hex_1b.hex_8b.Thm_FoundationsML_MultiClass_boosting_normalizer_convex_hessian_psd
-- name    : FoundationsML.MultiClass.boosting_normalizer_convex_hessian_psd
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:55:46.88205+00:00
-- url     : https://prove2.me/theorems/1b8beb5c-bc48-58e6-9684-5685ee945e5d
-- title:
--   $Z(a)=\sum_iw_ie^{\langle a,u_i\rangle}$ is convex, with gradient (A.2) and PSD Hessian (A.3) (Schapire–Singer Appendix A)
-- statement:
--   This is Appendix A, *Properties of $Z$*, of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, pp. 35–36, Eqs. (A.1)–(A.3). It justifies minimizing the normalization factor numerically, for instance by Newton's method (A.4).
--
--   **Setting.** Let $w_1,\dots,w_m\ge0$ be weights and $u_{ij}\in\mathbb R$ for $i\le m$, $j\le N$. In every case treated in the paper, the normalization factor has the form
--   $$Z(a)=\sum_{i=1}^mw_i\exp\Big(\sum_{j=1}^Na_ju_{ij}\Big),\qquad a\in\mathbb R^N.\tag{A.1}$$
--   Write $u_i=(u_{i1},\dots,u_{iN})$.
--
--   **Statement.**
--
--   1. $Z$ is convex on $\mathbb R^N$.
--   2. For every $a,x\in\mathbb R^N$, the function $\varphi(s)=Z(a+sx)$ is differentiable at every $t$, with
--   $$\varphi'(t)=\sum_iw_i\exp\Big(\sum_j(a+tx)_ju_{ij}\Big)\,(x\cdot u_i).$$
--   Taking $x$ to be the $k$-th basis vector and $t=0$ gives the gradient formula (A.2):
--   $$\nabla_kZ=\sum_iw_ie^{\sum_ja_ju_{ij}}u_{ik}.$$
--   3. $\varphi'$ is in turn differentiable, with
--   $$\varphi''(t)=\sum_iw_i\exp\Big(\sum_j(a+tx)_ju_{ij}\Big)\,(x\cdot u_i)^2=x^T\,\nabla^2Z(a+tx)\,x.$$
--   This is the Hessian quadratic form (A.3).
--   4. This quadratic form is nonnegative: $x^T\nabla^2Z\,x\ge0$, so the Hessian is positive semidefinite.
--
--   **Formalization Note.** Convexity is stated as `ConvexOn ℝ Set.univ` for functions `Fin N → ℝ`. Derivatives are stated along lines $s\mapsto a+s\,x$, which gives the gradient and the Hessian quadratic form without matrix notation. The normalization $\sum_iw_i=1$ in (A.1) is not needed.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), pp. 35-36, Appendix A (Properties of Z), Eqs. (A.1)-(A.3) and the positive semidefiniteness computation

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem boosting_normalizer_convex_hessian_psd (m N : ℕ) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) (u : Fin m → Fin N → ℝ) :
    ConvexOn ℝ Set.univ (fun a : Fin N → ℝ => ∑ i, w i * Real.exp (∑ j, a j * u i j)) ∧
    ∀ a x : Fin N → ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (∑ j, (a + s • x) j * u i j))
        (∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * ∑ j, x j * u i j) t ∧
      HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (∑ j, (a + s • x) j * u i j) *
          ∑ j, x j * u i j)
        (∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * (∑ j, x j * u i j) ^ 2) t ∧
      0 ≤ ∑ i, w i * Real.exp (∑ j, (a + t • x) j * u i j) * (∑ j, x j * u i j) ^ 2 := by sorry

end FoundationsML.MultiClass
