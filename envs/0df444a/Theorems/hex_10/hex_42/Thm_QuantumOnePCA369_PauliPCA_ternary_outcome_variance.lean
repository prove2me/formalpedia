-- Prove2me | Theorems.hex_10.hex_42.Thm_QuantumOnePCA369_PauliPCA_ternary_outcome_variance
-- name    : QuantumOnePCA369.PauliPCA.ternary_outcome_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:54:32.707285+00:00
-- url     : https://prove2.me/theorems/104277eb-4e63-5bff-8d5a-8847cac67350
-- title:
--   $\operatorname{Var}(Z)\le\Pr[Z\ne0]$ for $Z\in\{-1,0,1\}$ (proof of Lemma 3.6)
-- statement:
--   Let $Z$ be a real random variable on a finite probability space, $\Pr[\omega]=p_\omega\ge0$ with $\sum_\omega p_\omega=1$, taking values in $\{-1,0,1\}$. Then
--
--   $$\operatorname{Var}(Z)=\sum_\omega p_\omega\bigl(Z(\omega)-\mathbb EZ\bigr)^2\ \le\ \Pr[Z\ne0].$$
--
--   In the proof of Lemma 3.6, $Z=\mathbf 1\{s^{(r,x,j)}=s\}\,O^{(r,x,j)}$ is the product of the prefix indicator and a $\pm1$ Pauli outcome. Its variance is at most the probability $\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$ of observing the prefix $s$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "$\mathbb E[(\hat\rho-\mathbb E[\hat\rho\mid A,c])^2\mid A,c]=\frac1{2^\ell}\sum_x\mathbb E[(\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}-\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho))^2\mid A,c]\,\pi_s(x)^2\preceq\frac1{2^\ell}\sum_x\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)\,\pi_s(x)^2$."

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem ternary_outcome_variance :
    ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → ∀ (Z : Ω → ℝ), (∀ ω, Z ω = -1 ∨ Z ω = 0 ∨ Z ω = 1) → ∑ ω, p ω * (Z ω - ∑ ω', p ω' * Z ω') ^ 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => Z ω ≠ 0), p ω := by sorry

end QuantumOnePCA369.PauliPCA
