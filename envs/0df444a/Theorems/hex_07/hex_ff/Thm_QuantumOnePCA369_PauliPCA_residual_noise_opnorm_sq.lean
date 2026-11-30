-- Prove2me | Theorems.hex_07.hex_ff.Thm_QuantumOnePCA369_PauliPCA_residual_noise_opnorm_sq
-- name    : QuantumOnePCA369.PauliPCA.residual_noise_opnorm_sq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:43:51.887256+00:00
-- url     : https://prove2.me/theorems/07ffbf62-b6ad-5f6a-bd17-652d38223624
-- title:
--   $\|(I-\Pi)\nu\|^2\le\mathrm{tr}(\nu)\,\|(I-\Pi)\nu(I-\Pi)\|$ for $\nu\succeq0$ (Lemma 4.2)
-- statement:
--   Let $\nu$ be a positive semidefinite $d\times d$ complex matrix and let $\Pi$ be a Hermitian $d\times d$ matrix (in the application, an orthogonal projection). Then, in the spectral (operator) norm $\|\cdot\|_\infty$,
--
--   $$\|(I-\Pi)\nu\|_\infty^2\ \le\ \mathrm{tr}(\nu)\,\|(I-\Pi)\nu(I-\Pi)\|_\infty .$$
--
--   This is the first inequality in the bound on $\|(I-\Pi)\nu\|_\infty$ in the proof of Lemma 4.2, where $\nu\succeq0$ is the non-spike part of $\sigma=\lambda|v\rangle\langle v|+\nu$ and $\Pi$ projects onto the top-$k$ eigenspace of the noisy matrix $\hat\sigma$. It converts a bound on the compressed noise $(I-\Pi)\nu(I-\Pi)$ into a bound on the off-diagonal block $(I-\Pi)\nu$.
--
--   **Formalization Note** The norm is Mathlib's $\ell^2$ operator norm on matrices (`Matrix.Norms.L2Operator`), and $\mathrm{tr}(\nu)$ is the real part of the trace.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Note that $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$. And hence, $\|(I-\Pi)\nu\|^2_\infty\le\mathrm{tr}(\nu)\cdot\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$." (first inequality)

import Mathlib

open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem residual_noise_opnorm_sq :
    ∀ {d : ℕ} (ν Q : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → Q.IsHermitian → ‖(1 - Q) * ν‖ ^ 2 ≤ ν.trace.re * ‖(1 - Q) * ν * (1 - Q)‖ := by sorry

end QuantumOnePCA369.PauliPCA
