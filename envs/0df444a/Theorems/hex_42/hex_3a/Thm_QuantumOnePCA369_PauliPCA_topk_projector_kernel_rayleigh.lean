-- Prove2me | Theorems.hex_42.hex_3a.Thm_QuantumOnePCA369_PauliPCA_topk_projector_kernel_rayleigh
-- name    : QuantumOnePCA369.PauliPCA.topk_projector_kernel_rayleigh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:40:24.991269+00:00
-- url     : https://prove2.me/theorems/423af1c1-7fbf-5015-bec3-37356351acfd
-- title:
--   Lemma 4.2 (spectral property of $\Pi$): $\Pi w=0\Rightarrow\langle w|A|w\rangle\le\lambda_{k+1}(A)\|w\|^2$
-- statement:
--   Let $A$ be a Hermitian matrix on $\mathbb C^\iota$ with eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\dots$, and let $k<\dim$. Let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $A$. That is, $\Pi^2=\Pi=\Pi^\dagger$, $\operatorname{rank}\Pi=k$, $\Pi A=A\Pi$, and every unit vector in the range of $\Pi$ has Rayleigh quotient at least that of every unit vector in its kernel, so any choice among degenerate eigenvalues is allowed. Then every $w$ with $\Pi w=0$ satisfies
--
--   $$\langle w|A|w\rangle\le\lambda_{k+1}(A)\,\|w\|^2 .$$
--
--   This is the "spectral property of $\Pi$" used in the proof of Lemma 4.2. Applied to $w=(I-\Pi)v$ with $A=\hat\sigma$, it bounds the energy of $v$ outside the selected top-$k$ subspace by the $(k+1)$-st eigenvalue of the noisy matrix. The eigenvalue chain $\lambda_{k+1}(\hat\sigma)\le\mathrm{tr}(\nu)/k+\|\xi\|_\infty$ then gives inequality (2).
--
--   **Formalization Note** "Top-$k$ projector" is the platform predicate `IsTopKProj A P k`. `eigenvalues₀ ⟨k,_⟩` is the $(k+1)$-st largest eigenvalue, since the indices start at $0$. $\langle w|A|w\rangle$ is `(braket w (A *ᵥ w)).re` and $\|w\|^2$ is `normSq2 w`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "Let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$ (choosing an arbitrary top-$k$ eigenspace in case of degeneracy) ... We bound the energy two ways. Using the spectral property of $\Pi$, $\lambda\langle v|(I-\Pi)|v\rangle^2\le\langle v|(I-\Pi)\sigma(I-\Pi)|v\rangle=\dots\le(\lambda_{k+1}(\hat\sigma)+\|\xi\|_\infty)\langle v|(I-\Pi)|v\rangle$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem topk_projector_kernel_rayleigh :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A P : Matrix ι ι ℂ) (hA : A.IsHermitian) (k : ℕ) (hk : k < Fintype.card ι), IsTopKProj A P k → ∀ w : ι → ℂ, P *ᵥ w = 0 → (braket w (A *ᵥ w)).re ≤ hA.eigenvalues₀ ⟨k, hk⟩ * normSq2 w := by sorry

end QuantumOnePCA369.PauliPCA
