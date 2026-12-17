-- Prove2me | Theorems.hex_3d.hex_1e.Thm_LeeYangTensors_lemma_4
-- name    : LeeYangTensors.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:02.646078+00:00
-- url     : https://prove2.me/theorems/3d1e2cdf-3987-5f06-b804-80469d1382e6
-- title:
--   Lemma 4 (Griffiths inequality): $\operatorname{Tr}(\rho P)\ge0$ for $LY(1)$ observables and states
-- statement:
--   Let $P$ be a Hermitian $n$-qubit operator with $P\in LY(1)$ and $\langle0^n|P|0^n\rangle>0$. Then for every $n$-qubit density matrix $\rho\in LY(1)$,
--
--   $$
--   \operatorname{Tr}(\rho P)\ge0 .
--   $$
--
--   This generalizes the Griffiths inequality for the ferromagnetic Ising model; the paper uses it with $P=|0^n\rangle\langle0^n|-|x\rangle\langle x|$ to show that $|\langle0^n|\psi\rangle|$ is the largest amplitude of an $LY(1)$ state.
--
--   **Formalization Note** $\operatorname{Tr}(\rho P)$ and $\langle0^n|P|0^n\rangle$ are real for Hermitian $\rho,P$, so the statement is about their real parts.
--
--   Differences from the source:
--   - encoding: ⟨0^n|P|0^n⟩ > 0 and Tr(ρP) ≥ 0 → 0 < (P 0 0).re and 0 ≤ (trace (ρ * P)).re; reason: both numbers are real for Hermitian P and ρ; ℂ carries no order by default
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 4 (Griffiths inequality), p. 7

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

namespace LeeYangTensors

theorem lemma_4 {n : ℕ} (P : QubitMatrix n) (hP : P.IsHermitian) (hPLY : IsLY 1 (opTensor P))
    (hP00 : 0 < (P 0 0).re) (ρ : QubitMatrix n) (hρ : IsDensity ρ)
    (hρLY : IsLY 1 (opTensor ρ)) :
    0 ≤ (Matrix.trace (ρ * P)).re := by sorry

end LeeYangTensors
