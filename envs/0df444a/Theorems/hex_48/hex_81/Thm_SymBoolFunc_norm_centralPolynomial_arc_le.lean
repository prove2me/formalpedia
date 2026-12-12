-- Prove2me | Theorems.hex_48.hex_81.Thm_SymBoolFunc_norm_centralPolynomial_arc_le
-- name    : SymBoolFunc.norm_centralPolynomial_arc_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.419586+00:00
-- url     : https://prove2.me/theorems/4881e1ae-9c8d-5530-b483-990aa9e154ca
-- title:
--   Small-arc bound for the central polynomial $\mathcal A$ (second bound of (4.8))
-- statement:
--   Let $1\le r\le n$ be integers and let $H_0,\dots,H_n\in\mathbb C$ satisfy $|H_k|\le1$ and the vanishing moment conditions
--   $$m_j(H)=\sum_{k=0}^n(-1)^k\binom nk k^jH_k=0\qquad(0\le j<r).$$
--   Put $c_0=e^{-3/2}$, $\varepsilon_0=c_0\sqrt{r/n}$, $\tau_0=\tanh(\varepsilon_0/2)$, $p_\pm=(1\pm\tau_0)/2$, $\kappa_0=c_0^2/256$,
--   $$b_k=(n+1)\int_{p_-}^{p_+}\binom nkp^k(1-p)^{n-k}\,dp,\qquad J_0=\{k:|k-n/2|\le n\tau_0/4\},$$
--   and define the **central polynomial**
--   $$\mathcal A(z)=\sum_{k\in J_0}H_kz^k+\sum_{k\notin J_0}b_kH_kz^k .$$
--   Then for every real $\theta$ with $|\theta|\le\varepsilon_0$,
--   $$\bigl|\mathcal A(-e^{i\theta})\bigr|\le3(n+1)\,e^{-\kappa_0 r}.$$
--
--   With $H_k=Z_k$ the sign word of a profile of deficit at least $r$, this is the second estimate of (4.8): $\mathcal A$ is small on the arc of angular radius $\varepsilon_0$ about $-1$. Together with $|\mathcal A|\le4(n+1)$ on the unit circle it is the input to Lemma 4.3 (vanishing integer Hankel determinants) in the proof of Theorem 4.1.
--
--   **Formalization Note.** The bound is stated for an arbitrary complex coefficient sequence $H$ bounded by $1$ with $r$ vanishing moments, rather than only for the sign word $Z$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 4.3, second bound in equation (4.8); auxiliary to Theorem 4.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FlatteningPolynomial.lean#L194-L243

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial

namespace SymBoolFunc

open Polynomial Finset MeasureTheory Set

theorem norm_centralPolynomial_arc_le {n r : ℕ} (hn : 0 < n) (hr0 : 0 < r) (hr : r ≤ n)
    (H : Fin (n + 1) → ℂ) (hH : ∀ k, ‖H k‖ ≤ 1) (hm : ∀ j < r, moment H j = 0)
    {θ : ℝ} (hθ : |θ| ≤ smallArcRadius n r) :
    ‖(centralPolynomial H r).eval (arcPoint θ)‖ ≤
      3 * (n + 1 : ℝ) * Real.exp (-flatteningDecay * r) := by sorry

end SymBoolFunc
