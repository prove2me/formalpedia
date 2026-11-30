-- Prove2me | Theorems.hex_07.hex_f3.Thm_OnlinePerceptronIsolation_Binary_shell_bound
-- name    : OnlinePerceptronIsolation.Binary.shell_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:38:18.139831+00:00
-- url     : https://prove2.me/theorems/07f30810-cd37-4f10-b049-bef3d0c134b2
-- title:
--   Thin-shell bound for the signed Gaussian score
-- statement:
--   This is the thin-shell estimate at the heart of the proof of Lemma 4.2 (Upper bound on uniqueness).
--
--   Let $m, r \ge 3$ be integers and let $Y_1,\dots,Y_r$ be independent standard Gaussian vectors in $\mathbb R^m$ (the columns of an $m\times r$ matrix with i.i.d. $N(0,1)$ entries). Let $\phi:\mathbb R^m\to\{\pm1\}$ be measurable and form the signed score
--   $$S \;=\; \frac{1}{\sqrt r}\sum_{i=1}^r \phi(Y_i)\,Y_i \in \mathbb R^m .$$
--   For $\theta\in\mathbb R^m$ and $\delta\ge 0$ write $\mathcal O_\theta=\{x : x_j\ge\theta_j\ \forall j\}$ for the upper orthant at $\theta$, and consider the shell $\mathcal O_\theta\setminus\mathcal O_{\theta+\delta\mathbf 1_m}$ (all coordinates at least $\theta_j$, at least one below $\theta_j+\delta$). There is an absolute constant $C>0$ such that for all such $m,r,\phi,\theta,\delta$,
--   $$\mathbb P\big(S\in\mathcal O_\theta\setminus\mathcal O_{\theta+\delta\mathbf 1_m}\big)\;\le\; C\left(\delta\sqrt{\log m}+\frac{(\log m)^{3/2}\log r+(\log m)^2}{\sqrt r}\right).$$
--
--   In the paper this is the chain (4.21)–(4.31): with $\mu=\mathbb E[\phi(Y_1)Y_1]$ and $W=S-\sqrt r\,\mu$, the high-dimensional central limit theorem for rectangles (Theorem A.1, i.e. Chernozhukov–Chetverikov–Koike 2023, Theorem 2.1, whose hypotheses are verified in Lemma A.5) compares $W$ with a Gaussian $Z\sim N(0,\Sigma)$ up to $O\big(((\log m)^{3/2}\log r+(\log m)^2)/\sqrt r\big)$, and Nazarov's inequality (Theorem A.2, using $\Sigma_{jj}\ge b_0>0$) bounds the Gaussian shell probability by $O(\delta\sqrt{\log m})$. Combined with Lemma A.3 ($\delta=\Theta(\sqrt{\log m / r})$) it yields Lemma 4.2.
--
--   **Formalization Note** The law of $(Y_1,\dots,Y_r)$ is `ABPOnline.gaussMat m r`, column $i$ being `fun j => Y (j, i)`; the score is `signingScore Y z` with $z_i=\phi(Y_i)$. The shell is `Set.Ici θ \ Set.Ici (θ + δ)` for the pointwise order on $\mathbb R^m$. The constant $C$ is quantified before all data.
-- source:
--   Li–Schoenbach, Online Algorithms Cannot Find Isolated Perceptron Solutions (STOC'27 submission #485), Section 4.2, proof of Lemma 4.2, printed pp.14–15 / PDF pp.16–17, Equations (4.21)–(4.31), using Theorem A.1 (= Chernozhukov, Chetverikov, Koike 2023, 'Nearly optimal central limit theorem and bootstrap approximations in high dimensions', Ann. Appl. Probab., arXiv:2012.09513, Theorem 2.1), Theorem A.2 (Nazarov's inequality) and Lemma A.5.

import Mathlib
import Definitions.hex_c7.hex_9b.Def_OnlinePerceptronIsolation_Binary_Uniqueness
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OnlinePerceptronIsolation.Binary

theorem shell_bound : ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ), 3 ≤ m → 3 ≤ r →
    ∀ (ϕ : (Fin m → ℝ) → ℝ), Measurable ϕ → (∀ y, ϕ y = 1 ∨ ϕ y = -1) →
    ∀ (θ : Fin m → ℝ) (δ : ℝ), 0 ≤ δ →
    (ABPOnline.gaussMat m r).real
        {Y | signingScore Y (fun i => ϕ (fun j => Y (j, i))) ∈
          Set.Ici θ \ Set.Ici (fun j => θ j + δ)} ≤
      C * (δ * Real.sqrt (Real.log m) +
        ((Real.log m) ^ (3 / 2 : ℝ) * Real.log r + (Real.log m) ^ 2) / Real.sqrt r) := by sorry

end OnlinePerceptronIsolation.Binary
