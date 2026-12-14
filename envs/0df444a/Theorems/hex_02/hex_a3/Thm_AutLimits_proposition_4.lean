-- Prove2me | Theorems.hex_02.hex_a3.Thm_AutLimits_proposition_4
-- name    : AutLimits.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:50.494483+00:00
-- url     : https://prove2.me/theorems/02a3896b-2884-55be-a2b4-2a437d434ec8
-- title:
--   Proposition 4 (p. 36) — Forms and factorizations of preserving- and exchange-type Cliffords
-- statement:
--   **Proposition 4** (arXiv:2609.19250v1, p. 36). For M = [[A, C],[B, D]] ∈ Sp(2k,F2): (1) if M is preserving-type, M = [[I,0],[Q,I]]·diag(A, A⁻ᵀ)·[[I,R],[0,I]] with A ∈ GL(k,F2) and Q = BA⁻¹, R = A⁻¹C symmetric; (2) if pure preserving-type, M = diag(A, A⁻ᵀ); (3) ΩM = [[B,D],[A,C]] and MΩ = [[C,A],[D,B]], and ΩM, MΩ are exchange-type iff M is preserving-type, pure iff M is pure; (4) if exchange-type, M = Ω·[[I,0],[Q,I]]·diag(B, B⁻ᵀ)·[[I,R],[0,I]] with B ∈ GL(k,F2), Q = AB⁻¹, R = B⁻¹D symmetric; (5) if pure exchange-type, M = Ω·diag(B, B⁻ᵀ) = [[0, B⁻ᵀ],[B, 0]].
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source: none.
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 4, p. 36

import Mathlib
import Definitions.hex_28.hex_1b.Def_AutLimits_Constructions

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 4** (forms and factorizations of preserving- and exchange-type Cliffords;
arXiv:2609.19250v1, pp. 36-37, Eqs. (B4)-(B8)). For `M = [[A, C], [B, D]] ∈ Sp(2k, F₂)`:
1. if `M` is preserving-type, `M = [[I, 0], [Q, I]] diag(A, A⁻ᵀ) [[I, R], [0, I]]` with
   `A ∈ GL(k, F₂)` and `Q = BA⁻¹`, `R = A⁻¹C` symmetric;
2. if `M` is pure preserving-type, `M = diag(A, A⁻ᵀ)`, `A ∈ GL(k, F₂)`;
3. `ΩM = [[B, D], [A, C]]`, `MΩ = [[C, A], [D, B]]`; `ΩM` and `MΩ` are exchange-type iff `M` is
   preserving-type (and preserving-type iff `M` is exchange-type), and pure iff `M` is pure;
4. if `M` is exchange-type, `M = Ω [[I, 0], [Q, I]] diag(B, B⁻ᵀ) [[I, R], [0, I]]` with
   `B ∈ GL(k, F₂)` and `Q = AB⁻¹`, `R = B⁻¹D` symmetric;
5. if `M` is pure exchange-type, `M = Ω diag(B, B⁻ᵀ) = [[0, B⁻ᵀ], [B, 0]]`. -/
theorem proposition_4 {k : ℕ} (M : Sp (Fin k)) :
    (IsPreservingType (toBMat M) → ∃ A : GLk k,
      (A : Matrix (Fin k) (Fin k) (ZMod 2)) = blkA (toBMat M) ∧
      (blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)))ᵀ =
        blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) ∧
      (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M))ᵀ =
        ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M) ∧
      toBMat M =
        Matrix.fromBlocks 1 0 (blkB (toBMat M) * ((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))) 1 *
          diagGL A *
          Matrix.fromBlocks 1 (((A⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkC (toBMat M)) 0 1) ∧
    (IsPurePreservingType (toBMat M) → ∃ A : GLk k, toBMat M = diagGL A) ∧
    (omegaMat (Fin k) * toBMat M =
        Matrix.fromBlocks (blkB (toBMat M)) (blkD (toBMat M)) (blkA (toBMat M)) (blkC (toBMat M)) ∧
      toBMat M * omegaMat (Fin k) =
        Matrix.fromBlocks (blkC (toBMat M)) (blkA (toBMat M)) (blkD (toBMat M)) (blkB (toBMat M)) ∧
      (IsExchangeType (omegaMat (Fin k) * toBMat M) ↔ IsPreservingType (toBMat M)) ∧
      (IsExchangeType (toBMat M * omegaMat (Fin k)) ↔ IsPreservingType (toBMat M)) ∧
      (IsPreservingType (omegaMat (Fin k) * toBMat M) ↔ IsExchangeType (toBMat M)) ∧
      (IsPreservingType (toBMat M * omegaMat (Fin k)) ↔ IsExchangeType (toBMat M)) ∧
      (IsPureExchangeType (omegaMat (Fin k) * toBMat M) ↔ IsPurePreservingType (toBMat M)) ∧
      (IsPureExchangeType (toBMat M * omegaMat (Fin k)) ↔ IsPurePreservingType (toBMat M)) ∧
      (IsPurePreservingType (omegaMat (Fin k) * toBMat M) ↔ IsPureExchangeType (toBMat M)) ∧
      (IsPurePreservingType (toBMat M * omegaMat (Fin k)) ↔ IsPureExchangeType (toBMat M))) ∧
    (IsExchangeType (toBMat M) → ∃ B : GLk k,
      (B : Matrix (Fin k) (Fin k) (ZMod 2)) = blkB (toBMat M) ∧
      (blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)))ᵀ =
        blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) ∧
      (((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M))ᵀ =
        ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M) ∧
      toBMat M = omegaMat (Fin k) *
        Matrix.fromBlocks 1 0 (blkA (toBMat M) * ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))) 1 *
          diagGL B *
          Matrix.fromBlocks 1 (((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) * blkD (toBMat M)) 0 1) ∧
    (IsPureExchangeType (toBMat M) → ∃ B : GLk k,
      toBMat M = omegaMat (Fin k) * diagGL B ∧
      toBMat M = Matrix.fromBlocks 0 ((B⁻¹ : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2))ᵀ
        (B : Matrix (Fin k) (Fin k) (ZMod 2)) 0) := by sorry

end AutLimits
