-- Prove2me | Theorems.hex_03.hex_3b.Thm_LeeYangTensors_lemma_12
-- name    : LeeYangTensors.lemma_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:47.336093+00:00
-- url     : https://prove2.me/theorems/033b5795-671d-56cb-a90c-82c993ab53a9
-- title:
--   Lemma 12: unique ground state of $H_s$ on connected graphs, even-weight with non-negative amplitudes
-- statement:
--   Let $n\ge2$, $0\le s<1$, and let the interaction graph $G$ on $n$ vertices be connected. Let $H_s=-\sum_{(i,j)\in E}|\phi_s\rangle\langle\phi_s|_{i,j}$ with $|\phi_s\rangle=|00\rangle+s|11\rangle$. Then:
--
--   1. the ground state of $H_s$ is non-degenerate: the smallest eigenvalue $\lambda_1$ of $H_s$ has a one-dimensional eigenspace;
--   2. the ground state can be chosen as a superposition of even-weight bit strings with non-negative amplitudes: there is a nonzero $\psi$ with $H_s\psi=\lambda_1\psi$, $\langle x|\psi\rangle=0$ for every odd-weight $x$, and $\langle x|\psi\rangle$ real and non-negative for every $x$.
--
--   A unique ground state is what makes the spectral gap $\lambda_2-\lambda_1$ positive and the adiabatic preparation from $s=0$ meaningful.
--
--   **Formalization Note** The ground energy is a real $\lambda_1$ that is an eigenvalue and bounds the real part of every eigenvalue from below (all eigenvalues of the Hermitian $H_s$ are real).
--
--   Differences from the source:
--   - reading: non-negative amplitudes → real, non-negative amplitudes in the computational basis; reason: 'amplitudes' of a superposition of bit strings are computational-basis amplitudes; −H_s is entrywise non-negative, so this holds (the printed proof shows positivity in the Hadamard basis and Z^{⊗n}ψ = ψ)
--   - encoding: the ground state can be chosen as … → ∃ ψ ≠ 0 in the λ1-eigenspace with the stated support and sign properties; reason: with a one-dimensional eigenspace every ground state is a multiple of this ψ
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 12, p. 22 (proof pp. 22-23)

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

open Module

namespace LeeYangTensors

theorem lemma_12 {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected) (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ l1 : ℝ, End.HasEigenvalue (Matrix.toLin' (eprLikeHam G s)) (l1 : ℂ) ∧
      (∀ μ : ℂ, End.HasEigenvalue (Matrix.toLin' (eprLikeHam G s)) μ → l1 ≤ μ.re) ∧
      finrank ℂ (End.eigenspace (Matrix.toLin' (eprLikeHam G s)) (l1 : ℂ)) = 1 ∧
      ∃ ψ : (Fin n → Fin 2) → ℂ, ψ ∈ End.eigenspace (Matrix.toLin' (eprLikeHam G s)) (l1 : ℂ) ∧
        ψ ≠ 0 ∧ ∀ x, (Odd (hammingWeight x) → ψ x = 0) ∧ (ψ x).im = 0 ∧ 0 ≤ (ψ x).re := by sorry

end LeeYangTensors
