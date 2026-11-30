-- Prove2me | Theorems.hex_39.hex_3a.Thm_QuantumOnePCA369_PauliPCA_pruning_noise_leak
-- name    : QuantumOnePCA369.PauliPCA.pruning_noise_leak
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:01:38.807056+00:00
-- url     : https://prove2.me/theorems/393a629c-99f9-593e-9131-2a0239aab078
-- title:
--   Noise leakage bound $\|(I-\Pi)\nu\|^2\le t^2/k+2t\|\xi\|$ (proof of Lemma 4.2)
-- statement:
--   Let $\sigma=\lambda|v\rangle\langle v|+\nu$ with $\lambda>0$, a (possibly non-unit) vector $|v\rangle$ and $\nu\succeq0$. Let $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian, let $k\ge1$, let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$, and let $t\ge\operatorname{tr}(\nu)$. Then for every vector $|y\rangle$,
--
--   $$\big\|(I-\Pi)\,\nu\,|y\rangle\big\|_2^2\;\le\;t\Big(\frac{t}{k}+2\|\xi\|_\infty\Big)\,\big\||y\rangle\big\|_2^2 .$$
--
--   Equivalently, in operator norm,
--
--   $$\|(I-\Pi)\nu\|_\infty^2\le\frac{t^2}{k}+2t\|\xi\|_\infty .$$
--
--   This is the bound $\|(I-\Pi)\nu\|_\infty^2\le\operatorname{tr}(\nu)\,\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\operatorname{tr}(\nu)^2/k+2\operatorname{tr}(\nu)\|\xi\|_\infty$ in the second half of the proof of Lemma 4.2, with explicit constants. It controls how much of the noise $\nu$ leaks from the discarded eigenspace back into the kept one. Together with the linear energy bound, it yields the quadratic-in-$\|\xi\|$ pruning estimate of Lemma 4.2.
--
--   **Formalization Note** The operator-norm inequality is stated pointwise on vectors $y$. `IsTopKProj` is the top-$k$ eigenprojection predicate and `opNorm` is the $\ell^2$ operator norm.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.2 (p. 13), proof, p. 14: $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$ and hence $\|(I-\Pi)\nu\|_\infty^2\le\operatorname{tr}(\nu)\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\frac{\operatorname{tr}(\nu)^2}{k}+2\operatorname{tr}(\nu)\|\xi\|_\infty$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pruning_noise_leak :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      ∀ y : ι → ℂ, normSq2 ((1 - Pj).mulVec (ν.mulVec y)) ≤ t * (t / k + 2 * opNorm ξ) * normSq2 y := by sorry

end QuantumOnePCA369.PauliPCA
