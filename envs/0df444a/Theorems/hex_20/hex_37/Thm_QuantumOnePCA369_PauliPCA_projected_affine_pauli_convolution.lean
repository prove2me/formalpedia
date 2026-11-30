-- Prove2me | Theorems.hex_20.hex_37.Thm_QuantumOnePCA369_PauliPCA_projected_affine_pauli_convolution
-- name    : QuantumOnePCA369.PauliPCA.projected_affine_pauli_convolution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:28:34.265222+00:00
-- url     : https://prove2.me/theorems/20378b0f-0b9b-5204-a7c7-ac64402921d4
-- title:
--   Lemma 3.3: $\tilde U^\dagger\sigma_{x,Ax+c}\tilde U=i^{x\cdot(Ax+c)-x\cdot Ax}\,2^n(u*v^\dagger)(x)$
-- statement:
--   Let $A\in\mathrm{Sym}_n(\mathbb F_2)$, $c,x\in\mathbb F_2^n$ and $\tilde U\in\mathbb C^{2^n\times k}$. Define the maps $u,v:\mathbb F_2^n\to\mathbb C^k$ of Algorithm 2 by
--
--   $$u(y)=i^{\,y\cdot Ay}\,\tilde U^\dagger|y\rangle,\qquad v(y)=i^{\,y\cdot Ay}(-1)^{y\cdot c}\,\tilde U^\dagger|y\rangle .$$
--
--   Then the projected Pauli matrix is a scalar multiple of the outer-product convolution of $u$ and $v$:
--
--   $$\tilde U^\dagger\sigma_{x,Ax+c}\tilde U=i^{\,x\cdot(Ax+c)-x\cdot Ax}\sum_{y\in\mathbb F_2^n}u(y)\,v(x+y)^\dagger=i^{\,x\cdot(Ax+c)-x\cdot Ax}\cdot2^n\,(u*v^\dagger)(x).$$
--
--   This is the step "by linearity" in the proof of Lemma 3.3. Every projected Pauli matrix on the affine space $\{(x,Ax+c)\}$ is one value of a single convolution. Algorithm 2 can therefore compute all $2^n$ of them with two fast Walsh–Hadamard transforms, using the convolution identity $\mathcal F(u*v^\dagger)=\hat u\hat v^\dagger$.
--
--   **Formalization Note** $y\cdot Ay$ is `quad4 A y` (integer quadratic form mod 4), $i^e$ is `iPow e`, $(-1)^b$ is `sgn b`, and $\tilde U^\dagger|y\rangle$ is `Uᴴ *ᵥ Pi.single y 1`. The convolution is written unnormalised, as the sum $\sum_y u(y)v(x+y)^\dagger=2^n(u*v^\dagger)(x)$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 2 (p. 8): "$u^{(r)}_s(x)=i^{x\cdot A_rx}\tilde U_s^\dagger|x\rangle$, $v^{(r)}_s(x)=i^{x\cdot A_rx}(-1)^{x\cdot c_r}\tilde U_s^\dagger|x\rangle$", outer-product convolution (§2, p. 5): "$(f*g^\dagger)(x)=\mathbb E_{y\sim\mathbb F_2^n}f(y)g(x+y)^\dagger$", and proof of Lemma 3.3 (p. 9): "By linearity, $\tilde U_s^\dagger\sigma_{x,A_rx+c_r}\tilde U_s=i^{x\cdot(A_rx+c_r)-x\cdot A_rx}\cdot2^{n-\ell}(u^{(r)}_s*v^{(r)\dagger}_s)(x)$".

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem projected_affine_pauli_convolution :
    ∀ {n k : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n) (U : Matrix (Bits n) (Fin k) ℂ), Uᴴ * pauli x (A *ᵥ x + c) * U = iPow (dot4 x (A *ᵥ x + c) - quad4 A x) • ∑ y : Bits n, vecMulVec (iPow (quad4 A y) • (Uᴴ *ᵥ Pi.single y 1)) (star ((iPow (quad4 A (x + y)) * sgn (dot2 (x + y) c)) • (Uᴴ *ᵥ Pi.single (x + y) 1))) := by sorry

end QuantumOnePCA369.PauliPCA
