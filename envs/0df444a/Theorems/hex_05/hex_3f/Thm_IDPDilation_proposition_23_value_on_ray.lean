-- Prove2me | Theorems.hex_05.hex_3f.Thm_IDPDilation_proposition_23_value_on_ray
-- name    : IDPDilation.proposition_23_value_on_ray
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:29.675635+00:00
-- url     : https://prove2.me/theorems/053f5312-6b8b-50df-968b-0138afa461fa
-- title:
--   Proposition 23 of [Lig26]: $h(M[i;i^2])=Mc_i$ when $M<L$
-- statement:
--   Let $\Gamma\ge1$, $L\ge1$ real, and consider the instance of Proposition 23 of [Lig26]: the matrix $A\in\mathbb Z^{2\times\Gamma}$ with columns $A_j=[j;\,j^2]$ and the separable objective $f(x)=\sum_jc_jx_j$ with $c_j=L^{\Gamma-j}$ on $x\ge0$ (and $+\infty$ if some $x_j<0$). Let
--
--   $$h(b)=\inf\{f(x):Ax=b,\ x\in\mathbb Z^\Gamma\}$$
--
--   be its value function. If $M$ is a nonnegative integer with $M<L$, then for every $i\in[\Gamma]$
--
--   $$h\big(M[i;\,i^2]\big)=M\,c_i=M\,L^{\Gamma-i}.$$
--
--   This is the first evaluation in the proof of Proposition 23. Together with convex extensibility along the line through $0$ and $M[i;i^2]$, it bounds $h(M[1;i])\le\frac Mic_i$, which eventually forces $i\mid M$ for all $i\le\Gamma$.
--
--   **Formalization Note** The value function is `FourBlockIP.FPT.valueFn A f 0 M z` evaluated at $z=[i;i^2]$, i.e. the infimum over integer $x$ with $Ax=Mz$. Columns are 0-indexed, so column $j_0$ corresponds to $i=j_0+1$ with cost $L^{\Gamma-1-j_0}$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, proof of Proposition 23: 'we evaluate the value function h(b) = min{c^T x | Ax = b, x ∈ Z^n_{≥0}} at the points h(0) = 0 and b = [Mi; Mi^2]. Note that M·e_i is a feasible solution for the latter right-hand side and attains objective value M c_i. If there exists another solution ... such solution must assign a strictly positive value to some x_j for j < i. Hence, the objective value of such alternative solution is at least c_j ≥ c_{i−1} = L^{Γ−i+1} = L c_i > M c_i, which shows that h([Mi; Mi^2]) = M c_i.'

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

namespace IDPDilation

theorem proposition_23_value_on_ray (Γ : ℕ) (f : SepConvexExt Γ) (Lr : ℝ) (hL1 : 1 ≤ Lr)
    (hf : ∀ (j : Fin Γ) (x : ℝ), f.coord j x =
      if 0 ≤ x then ((Lr ^ (Γ - 1 - j.val) * x : ℝ) : EReal) else ⊤)
    (M : ℕ) (hlt : (M : ℝ) < Lr) (j0 : Fin Γ) :
    valueFn (Matrix.of fun (a : Fin 2) (j : Fin Γ) => ((j.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) f 0 M
      (fun a => ((j0.val + 1 : ℕ) : ℤ) ^ (a.val + 1)) =
      ((M * Lr ^ (Γ - 1 - j0.val) : ℝ) : EReal) := by sorry

end IDPDilation
