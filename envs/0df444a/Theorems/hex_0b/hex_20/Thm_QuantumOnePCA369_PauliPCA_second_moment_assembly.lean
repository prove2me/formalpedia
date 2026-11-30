-- Prove2me | Theorems.hex_0b.hex_20.Thm_QuantumOnePCA369_PauliPCA_second_moment_assembly
-- name    : QuantumOnePCA369.PauliPCA.second_moment_assembly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:07.960582+00:00
-- url     : https://prove2.me/theorems/0b20305f-0c9e-5147-8d51-dac5a33aee2c
-- title:
--   Second-moment assembly $\|V_1+V_2+m^2\|\le3k(t^2+t/2^\ell)$ (proof of Lemma 3.6)
-- statement:
--   Let $k\ge1$, $\ell\in\mathbb N$ and $t\ge0$. Let $V_1,V_2,m$ be $d\times d$ complex matrices with, in the spectral norm,
--
--   $$\|V_1\|\le\frac{2k}{2^\ell}\,t,\qquad\|V_2\|\le2k\,t^2,\qquad\|m\|\le t .$$
--
--   Then
--
--   $$\|V_1+V_2+m^2\|\le3k\Bigl(t^2+\frac t{2^\ell}\Bigr).$$
--
--   This is the concluding step of the proof of Lemma 3.6. There $t=\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$ and the second moment of a round estimate decomposes as $\mathbb E\hat\rho^2=V_1+V_2+(\mathbb E\hat\rho)^2$: $V_1$ is the conditional measurement-noise variance, $V_2$ the variance of the Pauli-sampling mean, and $m=\mathbb E\hat\rho$ the compressed state.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (pp. 10–11): the two bounds $\mathbb E\,\mathbb E[(\hat\rho-\mathbb E[\hat\rho\mid A,c])^2\mid A,c]\preceq\frac{2k}{2^\ell}\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)$ and $\mathbb E[(\mathbb E[\hat\rho\mid A,c]-\mathbb E[\hat\rho])^2]\preceq2k\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$, then "To conclude, use a triangle inequality and note that by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$." Statement of Lemma 3.6: $\|\mathbb E\hat\rho^{(r)}_s\hat\rho^{(r)}_s\|_\infty\le3k\bigl(\operatorname{tr}(\cdot)^2+\operatorname{tr}(\cdot)/2^\ell\bigr)$.

import Mathlib

open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem second_moment_assembly :
    ∀ {d : ℕ} (k t : ℝ) (ℓ : ℕ) (V1 V2 m : Matrix (Fin d) (Fin d) ℂ), 1 ≤ k → 0 ≤ t → ‖V1‖ ≤ 2 * k / 2 ^ ℓ * t → ‖V2‖ ≤ 2 * k * t ^ 2 → ‖m‖ ≤ t → ‖V1 + V2 + m * m‖ ≤ 3 * k * (t ^ 2 + t / 2 ^ ℓ) := by sorry

end QuantumOnePCA369.PauliPCA
