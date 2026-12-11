-- Prove2me | Theorems.hex_3b.hex_46.Thm_DaviesMFHeis_lemma_D_7
-- name    : DaviesMFHeis.lemma_D_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:35.873865+00:00
-- url     : https://prove2.me/theorems/3b466116-20de-51a1-9351-a7930ec4416a
-- title:
--   Lemma D.7 — properties of $f_\beta$: smoothness, monotone $f''_\beta,f^{(4)}_\beta$, unique minimizer $x^*\le1-e^{-\beta}$, and its behaviour for $\beta<2$, $=2$, $>2$
-- statement:
--   **Lemma D.7.** Let $f_\beta(x)=-\frac\beta4x^2-H_b\big(\frac{1+x}2\big)$. For every $\beta\ge0$:
--
--   1. $f_\beta$ is continuous on $[0,1]$ and $C^\infty$ on $(0,1)$;
--   2. $f''_\beta$ and $f^{(4)}_\beta$ are strictly increasing on $[0,1)$;
--   3. $f_\beta$ has a unique minimizer $x^*$ on $[0,1]$;
--   4. $0\le x^*\le1-e^{-\beta}$.
--
--   Moreover: for $\beta<2$, $x^*=0$ and $f''_\beta(x^*)>0$; for $\beta=2$, $x^*=0$, $f''_\beta(x^*)=f'''_\beta(x^*)=0$ and $f^{(4)}_\beta(x^*)>0$; for $\beta>2$, $x^*>0$ and $f''_\beta(x^*)>0$.
--
--   The phase transition at $\beta=2$ is the change of the minimizer of this free energy.
--
--   **Formalization Note** $x^*$ is defined as the least minimizer of $f_\beta$ on $[0,1]$ (by item 3 it is the minimizer); derivatives are those of $f_\beta$ as a function on $\mathbb R$, which is smooth on $(-1,1)$.
--
--   Differences from the source:
--   - encoding: x* := the unique minimizer of f_β on [0,1] → xStar β := the infimum of the minimizers (the statement also asserts it is a minimizer); reason: equal once uniqueness (item 3) holds
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.7, p. 41

import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Set

namespace DaviesMFHeis

/-- **Lemma D.7** (p. 41). For all `β ≥ 0`: (i) `f_β` is continuous on `[0,1]` and `C^∞` on `(0,1)`;
(ii) `f''_β` and `f^{(4)}_β` are strictly increasing on `[0,1)`; (iii) `f_β` has a unique minimizer on
`[0,1]`; (iv) the minimizer satisfies `0 ≤ x* ≤ 1 − e^{−β}`. For `β < 2`: `x* = 0`, `f''_β(x*) > 0`.
For `β = 2`: `x* = 0`, `f''_β(x*) = f'''_β(x*) = 0`, `f^{(4)}_β(x*) > 0`. For `β > 2`: `x* > 0`,
`f''_β(x*) > 0`. -/
theorem lemma_D_7 (β : ℝ) (hβ : 0 ≤ β) :
    (ContinuousOn (fBeta β) (Icc 0 1) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fBeta β) (Ioo 0 1)) ∧
    (StrictMonoOn (iteratedDeriv 2 (fBeta β)) (Ico 0 1) ∧
      StrictMonoOn (iteratedDeriv 4 (fBeta β)) (Ico 0 1)) ∧
    (∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) x) ∧
    (xStar β ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) (xStar β) ∧
      0 ≤ xStar β ∧ xStar β ≤ 1 - Real.exp (-β)) ∧
    (β < 2 → xStar β = 0 ∧ 0 < iteratedDeriv 2 (fBeta β) (xStar β)) ∧
    (β = 2 → xStar β = 0 ∧ iteratedDeriv 2 (fBeta β) (xStar β) = 0 ∧
      iteratedDeriv 3 (fBeta β) (xStar β) = 0 ∧ 0 < iteratedDeriv 4 (fBeta β) (xStar β)) ∧
    (2 < β → 0 < xStar β ∧ 0 < iteratedDeriv 2 (fBeta β) (xStar β)) := by sorry

end DaviesMFHeis
