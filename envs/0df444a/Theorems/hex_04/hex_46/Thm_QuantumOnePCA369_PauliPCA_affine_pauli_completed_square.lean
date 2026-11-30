-- Prove2me | Theorems.hex_04.hex_46.Thm_QuantumOnePCA369_PauliPCA_affine_pauli_completed_square
-- name    : QuantumOnePCA369.PauliPCA.affine_pauli_completed_square
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:17:44.84171+00:00
-- url     : https://prove2.me/theorems/0446c987-517d-55db-9179-015922ec818b
-- title:
--   Lemma 3.3 (completing the square): $\sigma_{x,Ax+c}=i^{x\cdot(Ax+c)-x\cdot Ax}\sum_y i^{q(x+y)}(-i)^{q(y)}(-1)^{y\cdot c}|y+x\rangle\langle y|$
-- statement:
--   Let $A\in\mathrm{Sym}_n(\mathbb F_2)$ be a symmetric matrix over $\mathbb F_2$ and $c,x\in\mathbb F_2^n$. Write $q_A(y)=y\cdot Ay\bmod 4$ for the quadratic form with all entries lifted to $\{0,1\}\subset\mathbb Z$, and $x\cdot z$ for the integer dot product mod $4$. Then the Pauli matrix $\sigma_{x,Ax+c}$ factors as
--
--   $$\sigma_{x,Ax+c}=i^{\,x\cdot(Ax+c)-q_A(x)}\sum_{y\in\mathbb F_2^n} i^{\,q_A(x+y)}\,(-i)^{\,q_A(y)}\,(-1)^{y\cdot c}\,|y+x\rangle\langle y| .$$
--
--   This is the "completing the square" identity in the proof of Lemma 3.3. For $(x,z)$ on the random affine space $F=\{(x,Ax+c)\}$, $\sigma_{x,z}$ equals a scalar times a diagonal matrix, then the translation $\sigma_{x,0}$, then another diagonal matrix. The diagonals do not depend on $x$, so all projected Paulis $\tilde U^\dagger\sigma_{x,Ax+c}\tilde U$ become one outer-product convolution, computable with the fast Walsh–Hadamard transform (Algorithm 2).
--
--   **Formalization Note** $i^e$ for $e\in\mathbb Z/4$ is `iPow e`, $(-1)^b$ is `sgn b`, $q_A$ is `quad4 A` and $x\cdot z$ is `dot4 x z`, all from `Def_QuantumOnePCA369_PauliPCA_Basic`. The factor $(-i)^{q_A(y)}$ is written $i^{-q_A(y)}$ and $|y+x\rangle\langle y|$ is `vecMulVec (Pi.single (y+x) 1) (Pi.single y 1)`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.3 (pp. 8–9): "To start, note that $(x+y)\cdot A_r(x+y)=x\cdot A_r x+2x\cdot A_ry+y\cdot A_ry \bmod 4$, $y\cdot(A_rx+c_r)=y\cdot A_rx+y\cdot c_r\bmod 2$. Expand the Pauli matrix via (1). $\sigma_{x,A_rx+c_r}=\sum_y i^{x\cdot(A_rx+c_r)}(-1)^{y\cdot(A_rx+c_r)}|y+x\rangle\langle y|=i^{x\cdot(A_rx+c_r)-x\cdot Ax}\sum_y i^{(x+y)\cdot A_r(x+y)}(-i)^{y\cdot A_ry}(-1)^{y\cdot c_r}|y+x\rangle\langle y|$." Also §1.1 (p. 4), "Completing the square".

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem affine_pauli_completed_square :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (c x : Bits n), pauli x (A *ᵥ x + c) = iPow (dot4 x (A *ᵥ x + c) - quad4 A x) • ∑ y : Bits n, (iPow (quad4 A (x + y)) * iPow (-quad4 A y) * sgn (dot2 y c)) • vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by sorry

end QuantumOnePCA369.PauliPCA
