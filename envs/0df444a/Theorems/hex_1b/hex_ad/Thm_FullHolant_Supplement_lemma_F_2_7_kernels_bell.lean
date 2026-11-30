-- Prove2me | Theorems.hex_1b.hex_ad.Thm_FullHolant_Supplement_lemma_F_2_7_kernels_bell
-- name    : FullHolant.Supplement.lemma_F_2_7_kernels_bell
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:04:28.587176+00:00
-- url     : https://prove2.me/theorems/1badb17a-7635-5499-8d66-132ee3031d03
-- title:
--   §F.2.7 / (F.11) — contraction kernels $XBX$, $XB^{\mathsf T}X$, the Frobenius pairing, and transfers of the ordered Bell signatures
-- statement:
--   Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, and index binary signatures by $\{0,1\}^2$.
--
--   1. **Contraction kernel.** For an ordered binary $B$, the kernel $C = XBX$ satisfies
--   $$C(a,b) = B(1-a,\,1-b).$$
--   2. **Swapped inputs.** The kernel $XB^{\mathsf T}X$ satisfies $(XB^{\mathsf T}X)(a,b) = B(1-b,\,1-a)$.
--   3. **Frobenius pairing.** For binary $U, V$,
--   $$\langle U, V\rangle = \sum_{x \in \{0,1\}^2} U(x)V(x) = \operatorname{tr}(U^{\mathsf T}V).$$
--   4. **Bell transfers.** For the ordered Bell signatures $I = (1,0,0,1)$, $Z = (1,0,0,-1)$, $X = (0,1,1,0)$, $Y = (0,1,-1,0)$ of (F.11), the transfers $T_B = BX$ are
--   $$T_I = X, \qquad T_X = I, \qquad T_Y = Z, \qquad T_Z = Y,$$
--   and $Y^{\mathsf T} = -Y$.
--
--   Items 1–2 describe how a realized binary acts as a contraction kernel on two variables of a signature. Item 3 is the pairing used to test orthogonality of coefficient tensors. Item 4 shows that the transfers of the Bell signatures permute the Bell set, with $T_Y = Z$ the distinguished sign matrix.
--
--   **Formalization Note.** Bits are `Fin 2`, and $1 - a$ is `Fin.rev a`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.2.7 ('Connecting its two inputs through X-edges to variables i, j of f, in that order, gives the contraction kernel C = XBX, with C(a,b) = B(1−a,1−b). Swapping the inputs of B gives the kernel XB^T X ... For binary matrices this is the Frobenius pairing ⟨U,V⟩ = tr(U^T V) ... its transfer is T_B := BX'), p.F-10 (PDF p.28); ordered Bell signatures (F.11) and 'Y^T = −Y' in Remark F.6.3, p.F-28 (PDF p.46).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix

namespace FullHolant.Supplement

theorem lemma_F_2_7_kernels_bell :
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ, ∀ a b : Fin 2,
      (!![(0 : ℂ), 1; 1, 0] * B * !![(0 : ℂ), 1; 1, 0]) a b = B (Fin.rev a) (Fin.rev b)) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ, ∀ a b : Fin 2,
      (!![(0 : ℂ), 1; 1, 0] * Bᵀ * !![(0 : ℂ), 1; 1, 0]) a b = B (Fin.rev b) (Fin.rev a)) ∧
    (∀ U V : Matrix (Fin 2) (Fin 2) ℂ, ∑ x : Fin 2 × Fin 2, U x.1 x.2 * V x.1 x.2 = (Uᵀ * V).trace) ∧
    (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; 1, 0] ∧
     !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, 1] ∧
     !![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] = !![(1 : ℂ), 0; 0, -1] ∧
     !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] = !![(0 : ℂ), 1; -1, 0] ∧
     (!![(0 : ℂ), 1; -1, 0])ᵀ = -!![(0 : ℂ), 1; -1, 0]) := by sorry

end FullHolant.Supplement
