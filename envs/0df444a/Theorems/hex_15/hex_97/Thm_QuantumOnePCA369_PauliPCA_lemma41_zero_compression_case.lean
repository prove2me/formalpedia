-- Prove2me | Theorems.hex_15.hex_97.Thm_QuantumOnePCA369_PauliPCA_lemma41_zero_compression_case
-- name    : QuantumOnePCA369.PauliPCA.lemma41_zero_compression_case
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:32.461869+00:00
-- url     : https://prove2.me/theorems/15977f38-9709-55f9-b12b-20530d6f2f23
-- title:
--   Lemma 4.1, case $\Pi\sigma\Pi=0$: $\Pi\psi=0$ and the bound is immediate
-- statement:
--   Let $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ with $|\psi\rangle$ a unit vector, $\nu\succeq0$ and $\lambda\ge\Delta>0$, and let $\Pi$ be an orthogonal projection with $\Pi\sigma\Pi=0$. Then
--
--   1. $\|(I-\Pi)|\psi\rangle\|_2^2=1$, i.e. $\Pi|\psi\rangle=0$;
--   2. for every vector $|\hat\psi\rangle$,
--
--   $$1-|\langle\hat\psi|\psi\rangle|^2\ \le\ \frac{\lambda}{\Delta}\,\|(I-\Pi)|\psi\rangle\|_2^2 .$$
--
--   This is the first degenerate case in the proof of Lemma 4.1: if the compression kills $\sigma$, it kills the signal direction, and the first term of Lemma 4.1 alone is at least $\lambda/\Delta\ge1$. The conclusion therefore holds for any choice of $|\hat\psi\rangle$.
--
--   **Formalization Note** $\|x\|_2^2$ is `(star x ⬝ᵥ x).re`. The proof uses the platform theorem `projected_top_eigenvalue_lower` (item 1: $\lambda\|\Pi\psi\|^4\le\langle\Pi\psi|\Pi\sigma\Pi|\Pi\psi\rangle=0$).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Proof. If $\Pi\sigma\Pi=0$, the bound is immediate, and holds for any unit vector $|\hat\psi\rangle$."

import Mathlib

open Matrix
open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma41_zero_compression_case :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ) (ν P : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → 0 < Δ → Δ ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P = 0 → (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re = 1 ∧ 1 - Complex.normSq (star ψhat ⬝ᵥ ψ) ≤ lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by sorry

end QuantumOnePCA369.PauliPCA
