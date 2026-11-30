-- Prove2me | Theorems.hex_07.hex_61.Thm_IDPDilation_prop11_value_midpoint_convex
-- name    : IDPDilation.prop11_value_midpoint_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:43:48.234419+00:00
-- url     : https://prove2.me/theorems/076185b7-df93-59bd-b4aa-41a7d5377ed6
-- title:
--   Value functions of $[A\ I]$ for bounded dual treedepth are integer midpoint convex after an $M$-dilation (Koutecký–Lassota–Ligthart, Proposition 11)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$. There is a positive integer $M=M(d,\Delta)$ with the following property.
--
--   Let $A\in\mathbb Z^{m\times n}$ have entries bounded by $\|A\|_\infty\le\Delta$ and dual treedepth at most $d$, and let $[A\ I]\in\mathbb Z^{m\times(n+m)}$ be $A$ with the $m\times m$ identity matrix appended. Let $\bar f:\mathbb R^{n+m}\to\mathbb R\cup\{\infty\}$ be a separable convex function (a sum of univariate convex functions, one per coordinate) that is finite on the whole feasible region of $[A\ I]$, and let $r_0\in\mathbb Z^m$. Consider the value function
--
--   $$g(z)=\min\{\bar f(x): [A\ I]\,x=r_0+Mz,\ x\in\mathbb Z^{n+m}\},\qquad z\in\mathbb Z^m .$$
--
--   Then $g$ is integer midpoint convex: for all $z,z'\in\mathbb Z^m$ with $z+z'\in2\mathbb Z^m$,
--
--   $$g\Big(\frac{z+z'}{2}\Big)\le\frac{g(z)+g(z')}{2}.$$
--
--   This is the dual-treedepth case of Proposition 11 of the source: it supplies the integer midpoint convexity of the value function that the proximity framework of Section 3 requires for the block-structured instances arising in the proof of Theorem 2. The constant $M$ is the dilation factor of Ligthart's Corollary 13 applied at treedepth level $d+1$, because appending an identity matrix raises the dual treedepth by at most one.
--
--   **Formalization Note** Dual treedepth is the published definition `IDPDilation.DualTDLe`; $[A\ I]$, the separable convex extensions, the finiteness hypothesis, the value function (an extended real, read through `toReal`) and integer midpoint convexity are the published definitions `augment`, `SepConvexExt`, `EverywhereFinite`, `valueFn` and `IntMidpointConvex` of the mission. Entries are bounded by $\Delta$, and the constant is taken for $\max(\Delta,1)$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 18, Proposition 11 and its proof, dual-treedepth case: 'By taking M ... to be the product of the numbers from [Lig26] for d+1, we find that [A, I] has the IDP after an M-dilation ... Since this class of matrices is closed under inverting columns, Lemma 4 shows that (5) is convex extensible on any line, which again implies that it is integer midpoint convex.'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

namespace IDPDilation

open FourBlockIP.FPT

theorem prop11_value_midpoint_convex (d Δ : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
      DualTDLe A d Finset.univ →
      ∀ (r0 : Fin m → ℤ) (fbar : SepConvexExt (n + m)), EverywhereFinite (augment A) fbar →
        IntMidpointConvex (fun z => (valueFn (augment A) fbar r0 M z).toReal) := by sorry

end IDPDilation
