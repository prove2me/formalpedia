-- Prove2me | Theorems.hex_21.hex_4f.Thm_QuantumOnePCA369_PauliPCA_pruning_eq3
-- name    : QuantumOnePCA369.PauliPCA.pruning_eq3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:40:45.92982+00:00
-- url     : https://prove2.me/theorems/214f9531-70a5-4014-b7c7-4f642c0df03d
-- title:
--   Equation (3) of Lemma 4.2: the discarded part of $v$
-- statement:
--   Let $\hat\sigma=\lambda|v\rangle\langle v|+\nu+\xi$ with $\lambda\in\mathbb R$, a vector $|v\rangle$ and matrices $\nu,\xi$. Let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$, so that in particular $\Pi$ commutes with $\hat\sigma$. Then
--
--   $$\lambda\langle v|v\rangle\,(I-\Pi)|v\rangle=(I-\Pi)\hat\sigma(I-\Pi)|v\rangle-(I-\Pi)\nu|v\rangle-(I-\Pi)\xi|v\rangle .$$
--
--   This is equation (3) in the proof of Lemma 4.2. It writes the part of $|v\rangle$ discarded by the top-$k$ projection through the restriction of $\hat\sigma$ to the discarded eigenspace and the two perturbations $\nu$ and $\xi$. Taking an inner product with the unit vector along $(I-\Pi)|v\rangle$ then gives the second, quadratic-in-$\|\xi\|$ energy bound of Lemma 4.2.
--
--   **Formalization Note** `IsTopKProj` is the top-$k$ eigenprojection predicate. Only its projection and commutation parts are used, so no positivity or Hermiticity of $\nu,\xi$ is required.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14), equation (3): "since $(I-\Pi)$ commutes with $\hat\sigma$ and $\sigma|v\rangle=\lambda\langle v|v\rangle|v\rangle+\nu|v\rangle$, $\lambda\langle v|v\rangle(I-\Pi)|v\rangle=(I-\Pi)\hat\sigma(I-\Pi)|v\rangle-(I-\Pi)\nu|v\rangle-(I-\Pi)\xi|v\rangle$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem pruning_eq3 :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam : ℝ) (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      ((lam * normSq2 v : ℝ) : ℂ) • (1 - Pj).mulVec v =
        ((1 - Pj) * ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) * (1 - Pj)).mulVec v
          - (1 - Pj).mulVec (ν.mulVec v) - (1 - Pj).mulVec (ξ.mulVec v) := by sorry

end QuantumOnePCA369.PauliPCA
