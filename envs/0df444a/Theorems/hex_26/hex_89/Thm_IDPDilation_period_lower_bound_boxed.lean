-- Prove2me | Theorems.hex_26.hex_89.Thm_IDPDilation_period_lower_bound_boxed
-- name    : IDPDilation.period_lower_bound_boxed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:01:21.925308+00:00
-- url     : https://prove2.me/theorems/268977b0-5341-5a49-a7ef-9b7360d9e119
-- title:
--   Proposition 23 of [Lig26] with finite variable upper bounds: the period must be at least $\mathrm{lcm}\{1,\dots,\Gamma\}$
-- statement:
--   Let $\Gamma\ge0$, $L=\mathrm{lcm}\{1,\dots,\Gamma\}$, and let $A\in\mathbb Z^{2\times\Gamma}$ have columns $A_i=[i;\,i^2]$ for $i\in[\Gamma]$. Let $u\in\mathbb R^\Gamma$ be finite upper bounds with $u_i\ge L$ for all $i$, and consider the separable convex objective
--
--   $$f(x)=\sum_{i=1}^{\Gamma}f_i(x_i),\qquad f_i(x_i)=\begin{cases}L^{\Gamma-i}\,x_i&0\le x_i\le u_i,\\\infty&\text{otherwise.}\end{cases}$$
--
--   If $M\ge1$ is such that the value function
--
--   $$h(b)=\min\{f(x): Ax=Mb,\ x\in\mathbb Z^\Gamma\}$$
--
--   is convex extensible along every line in $\mathbb R^2$, then $M\ge L$.
--
--   With $\Gamma=\lfloor\sqrt\Delta\rfloor$ the entries of $A$ are bounded by $\Delta$ and $L=2^{\Omega(\sqrt\Delta)}$, so the superpolynomial lower bound of Proposition 23 persists when all variables carry finite upper bounds, as remarked after Proposition 23 in [Lig26]. Without upper bounds this is `IDPDilation.period_lower_bound`.
--
--   **Formalization Note** The objective is a `SepConvexExt` whose coordinates are given by the displayed formula, with column $j$ (0-indexed) corresponding to $i=j+1$ and cost exponent $\Gamma-1-j$. The value function is `valueFn` with offset $0$, and convex extensibility along lines is `ConvexExtensibleOnExt` on lattice points of every rank-one affine subspace.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, remark after the proof of Proposition 23: 'Note that from the proof it is clear that the same lower bound applies for finite variable upper bounds.' Construction from the proof of Proposition 23: Γ = ⌊√∆⌋, L = lcm{1,...,Γ}, columns A_i = [i; i^2], costs c_i = L^{Γ−i}.

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem period_lower_bound_boxed (Γ : ℕ) (u : Fin Γ → ℝ) (f : SepConvexExt Γ)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x ∧ x ≤ u j then
        (((((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (hu : ∀ j, (((Finset.Icc 1 Γ).lcm id : ℕ) : ℝ) ≤ u j) (M : ℕ) (hM : 1 ≤ M)
    (hconv : ∀ Lline : AffineSubspace ℝ (Fin 2 → ℝ), Module.finrank ℝ Lline.direction = 1 →
      ConvexExtensibleOnExt
        (valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M)
        {z | castVec z ∈ Lline}) :
    (Finset.Icc 1 Γ).lcm id ≤ M := by sorry

end IDPDilation
