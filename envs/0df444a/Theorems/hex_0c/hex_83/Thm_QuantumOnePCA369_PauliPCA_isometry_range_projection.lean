-- Prove2me | Theorems.hex_0c.hex_83.Thm_QuantumOnePCA369_PauliPCA_isometry_range_projection
-- name    : QuantumOnePCA369.PauliPCA.isometry_range_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:45:38.964427+00:00
-- url     : https://prove2.me/theorems/0c83abe9-0625-5360-a0cc-9b926ad7b9db
-- title:
--   $UU^\dagger$ is a projection with $\mathrm{tr}(UU^\dagger)=K$ when $U^\dagger U=I_K$
-- statement:
--   Let $U$ be an $N\times K$ complex matrix with orthonormal columns, $U^\dagger U=I_K$. Then $\Pi=UU^\dagger$ is the orthogonal projection onto the column space of $U$, and its trace is the dimension $K$:
--
--   1. $\Pi^\dagger=\Pi$;
--   2. $\Pi^2=\Pi$;
--   3. $\mathrm{tr}(UU^\dagger)=K$.
--
--   In the algorithm the current subspace at prefix $s$ is stored as an isometry $\tilde U_s$ with $k_0\le2k$ columns, and $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$. In the proof of Lemma 3.6, the twirling identity turns the second moment of the projected Pauli frame into $\mathrm{tr}(\tilde U_s\tilde U_s^\dagger)I_{k_0}$, and item 3 bounds it by $k_0\le2k$. This gives the $2k$ factor in the variance bound.
--
--   **Formalization Note** The isometry condition is `Uᴴ * U = 1`; $K$ is `Fintype.card κ` for the column index type `κ`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "By the twirling identity, $\sum_x\mathbb E[\pi_s(x)^2]=\frac{1}{2^{n-\ell}}\tilde U_s^\dagger\big(\sum_{x,z}\sigma_{x,z}\tilde U_s\tilde U_s^\dagger\sigma_{x,z}\big)\tilde U_s=\mathrm{tr}\big(\tilde U_s\tilde U_s^\dagger\big)I_{k_0}$. Hence, $\mathbb E\,\mathbb E[(\hat\rho-\mathbb E[\hat\rho|A,c])^2|A,c]\preceq\frac{2k}{2^\ell}\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)$" — where $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$ is the projection onto the current subspace and $\mathrm{tr}(\tilde U_s\tilde U_s^\dagger)$ equals its dimension $k_0\le2k$.

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem isometry_range_projection :
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (U : Matrix ι κ ℂ), Uᴴ * U = 1 → (U * Uᴴ)ᴴ = U * Uᴴ ∧ (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ ∧ (U * Uᴴ).trace = (Fintype.card κ : ℂ) := by sorry

end QuantumOnePCA369.PauliPCA
