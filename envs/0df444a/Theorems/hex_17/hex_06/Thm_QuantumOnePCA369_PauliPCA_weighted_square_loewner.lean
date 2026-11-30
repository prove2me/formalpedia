-- Prove2me | Theorems.hex_17.hex_06.Thm_QuantumOnePCA369_PauliPCA_weighted_square_loewner
-- name    : QuantumOnePCA369.PauliPCA.weighted_square_loewner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:48:23.615064+00:00
-- url     : https://prove2.me/theorems/1706e70d-9467-58b6-99c5-d01a43a168bd
-- title:
--   $\sum_xv_x\pi_x^2\preceq P\sum_x\pi_x^2$ for $0\le v_x\le P$ (proof of Lemma 3.6)
-- statement:
--   Let $\iota$ be a finite index set, $P\in\mathbb R$, and for each $x\in\iota$ let $\pi_x$ be a Hermitian $d\times d$ matrix and $v_x$ a real number with $0\le v_x\le P$. Then, in the Loewner order,
--
--   $$\sum_x v_x\,\pi_x^2\ \preceq\ P\sum_x\pi_x^2 .$$
--
--   In the proof of Lemma 3.6, $v_x$ is the conditional variance of the measurement outcome $\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}$ and $P=\operatorname{tr}((|s\rangle\langle s|\otimes I)\rho)$. This is the step that replaces the $x$-dependent variances by their common upper bound, after which the twirling identity evaluates $\sum_x\mathbb E\pi_s(x)^2$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "$\mathbb E[(\hat\rho-\mathbb E[\hat\rho\mid A,c])^2\mid A,c]=\frac1{2^\ell}\sum_x\mathbb E[(\mathbf 1\{s^{(r,x,j)}=s\}O^{(r,x,j)}-\operatorname{tr}(|s\rangle\langle s|\otimes\sigma_{x,Ax+c}\rho))^2\mid A,c]\,\pi_s(x)^2\preceq\frac1{2^\ell}\sum_x\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)\,\pi_s(x)^2$."

import Mathlib

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem weighted_square_loewner :
    ∀ {d : ℕ} {ι : Type} [Fintype ι] (v : ι → ℝ) (P : ℝ) (π : ι → Matrix (Fin d) (Fin d) ℂ), (∀ x, 0 ≤ v x ∧ v x ≤ P) → (∀ x, (π x).IsHermitian) → ∑ x, v x • (π x * π x) ≤ P • ∑ x, π x * π x := by sorry

end QuantumOnePCA369.PauliPCA
