-- Prove2me | Theorems.hex_14.hex_66.Thm_LeeYangTensors_lemma_2
-- name    : LeeYangTensors.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:48.8185+00:00
-- url     : https://prove2.me/theorems/1466df1b-a924-5d2d-9366-09e3ea1bd48d
-- title:
--   Lemma 2: two-qubit criterion for $LY(1)$ (corrected: 'if' direction needs $\psi_{00}\neq0$, $|\psi_{10}|\le|\psi_{00}|$)
-- statement:
--   Let $\psi$ be a two-qubit tensor with entries $\psi_{x_1x_2}$, so that $f_\psi(z)=\psi_{00}+\psi_{10}z_1+\psi_{01}z_2+\psi_{11}z_1z_2$. Then $\psi\in LY(1)$ if and only if $\psi_{00}\neq0$, $|\psi_{10}|\le|\psi_{00}|$, and
--
--   $$
--   |\psi_{10}\psi_{00}^*-\psi_{11}\psi_{01}^*|+|\psi_{11}\psi_{00}-\psi_{10}\psi_{01}|\le|\psi_{00}|^2-|\psi_{01}|^2. \tag{5}
--   $$
--
--   In particular every two-qubit $\psi\in LY(1)$ satisfies (5), as printed in the paper. The two added conditions are themselves consequences of $\psi\in LY(1)$ (take $z=0$, and $z_2=0$), so the statement is still a characterization of $LY(1)$ in dimension two.
--
--   Differences from the source:
--   - correction: ψ ∈ LY(1) iff (5) → ψ ∈ LY(1) iff (ψ00 ≠ 0 ∧ |ψ10| ≤ |ψ00| ∧ (5)); reason: the 'if' direction is false as printed: ψ = |00⟩+|01⟩+2|10⟩+2|11⟩ satisfies (5) with both sides 0 but f_ψ = (1+z2)(1+2z1) vanishes at z1 = −1/2 in the open unit polydisk, and ψ = |10⟩+|11⟩ satisfies (5) but f_ψ(0) = 0; the Möbius criterion of [35] used in the proof needs |ψ00| > |ψ01|. The 'only if' direction is kept exactly and both added conjuncts follow from ψ ∈ LY(1); excluded cases of the printed 'if': |ψ00| = |ψ01| with |ψ10| > |ψ00|, and ψ00 = ψ01 = 0
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 2, Eq. (5), p. 5

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic

open ComplexConjugate

namespace LeeYangTensors

theorem lemma_2 (ψ : Tensor 2) :
    IsLY 1 ψ ↔
      (ψ ![0, 0] ≠ 0 ∧ ‖ψ ![1, 0]‖ ≤ ‖ψ ![0, 0]‖ ∧
        ‖ψ ![1, 0] * conj (ψ ![0, 0]) - ψ ![1, 1] * conj (ψ ![0, 1])‖
            + ‖ψ ![1, 1] * ψ ![0, 0] - ψ ![1, 0] * ψ ![0, 1]‖
          ≤ ‖ψ ![0, 0]‖ ^ 2 - ‖ψ ![0, 1]‖ ^ 2) := by sorry

end LeeYangTensors
