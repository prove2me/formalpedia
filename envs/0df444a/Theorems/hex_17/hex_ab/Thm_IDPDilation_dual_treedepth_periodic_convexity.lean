-- Prove2me | Theorems.hex_17.hex_ab.Thm_IDPDilation_dual_treedepth_periodic_convexity
-- name    : IDPDilation.dual_treedepth_periodic_convexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:48.630482+00:00
-- url     : https://prove2.me/theorems/17ab4dea-5236-5e2b-9e64-a11295689428
-- title:
--   Periodic convexity on $\mathbb Z^d\times\{0\}$ for bounded dual treedepth (Corollary 13 + Lemma 17, as in the proofs of Theorems 19 and 3)
-- statement:
--   Let $d,e,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M=M(d,e,\Delta)$ with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{(d+m')\times n}$ be an integer matrix of dual treedepth at most $e$, for any $m'$ and $n$, let $r\in\mathbb Z^{d+m'}$, and let $f:\mathbb R^n\to\mathbb R\cup\{+\infty\}$ be separable convex. Then the value function
--
--   $$z\ \mapsto\ h(z)=\min\Big\{f(x)\ :\ Ax=r+M\begin{bmatrix}z\\0\end{bmatrix},\ x\in\mathbb Z^n\Big\},\qquad z\in\mathbb Z^d,$$
--
--   with values in $\mathbb R\cup\{\pm\infty\}$, is convex extensible on $\mathbb Z^d$: it is the restriction to $\mathbb Z^d$ of a convex function on $\mathbb R^d$.
--
--   This is the periodic convexity statement used, with the global-variable framework (Lemma 18), to solve integer programs with a few large-coefficient constraints and a bounded dual treedepth part (Theorem 19), and $n$-fold integer programs with large linking coefficients (Theorem 3). The period depends only on $d$, $e$ and $\Delta$.
--
--   **Formalization Note** Only the existence of $M$ is stated; the source's period is $M=O(G)^{d(d+1)}\cdot N$ with $N$ from Corollary 13 and $G=O(\Delta)^{2^{e}}$. Dual treedepth is `IDPDilation.DualTDLe A e Finset.univ`, the value function is the platform's `valueFn`, and convex extensibility of an extended-real function is `ConvexExtensibleOnExt`. The first $d$ rows are those that vary, matching Lemma 17.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 37, proof of Theorem 19: 'We now compute a period M for which (12) is convex extensible by applying Corollary 13 and Lemma 17 … [A, I] and the further extended A′ in the statement of Lemma 17 are both constraint matrices with a dual treedepth of at most ℓr + d and coefficients bounded by Δ. Hence, we can bound G ≤ g∞(A′) ≤ g1(A′) ≤ O(Δ)^{2^{ℓr+d}} [33] and Corollary 13 shows that [A, I] has the IDP after an N-dilation … Lemma 17 shows that we obtain our desired periodic convexity of (12)'; the same argument appears in the proof of Theorem 3 (p. 24). Cited as [Lig26] in the mission source.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem dual_treedepth_periodic_convexity (d e Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m' n : ℕ} (A : Matrix (Fin (d + m')) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A e Finset.univ → ∀ (r : Fin (d + m') → ℤ) (f : SepConvexExt n),
        ConvexExtensibleOnExt (fun z : Fin d → ℤ => valueFn A f r M
          (fun a => Sum.elim z (0 : Fin m' → ℤ) (finSumFinEquiv.symm a))) Set.univ := by sorry

end IDPDilation
