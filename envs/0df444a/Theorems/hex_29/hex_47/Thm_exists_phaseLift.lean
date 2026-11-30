-- Prove2me | Theorems.hex_29.hex_47.Thm_exists_phaseLift
-- name    : exists_phaseLift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:32:39.559643+00:00
-- url     : https://prove2.me/theorems/2947541c-39db-5372-be5b-92a24d8903d0
-- title:
--   exists phase Lift: exists phase Lift
-- statement:
--   **Global eigenphase lifts.** A unitary path `V` on `[0, b]` (finite dimensions) with
--   `V(0) = 1` and right derivative `V' = i V A`, `A(t)` self-adjoint, has global continuous
--   eigenphase lifts starting at `0`, whose right derivatives are diagonal entries of `A(t)` in
--   orthonormal bases.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5090-L5153
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5090-L5153

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem exists_phaseLift (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) :
    ∃ lam : Fin n → ℝ → ℝ, IsPhaseLift V A b lam := by sorry
