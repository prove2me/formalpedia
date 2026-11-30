-- Prove2me | Theorems.hex_34.hex_f2.Thm_phase_cost_finiteDim
-- name    : phase_cost_finiteDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:52.652113+00:00
-- url     : https://prove2.me/theorems/34f2a419-56c4-5cd6-8281-7480ae84c401
-- title:
--   phase cost finite Dim: phase cost finite Dim
-- statement:
--   The crossing-cost estimate in finite dimensions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5333-L5408
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5333-L5408

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem phase_cost_finiteDim {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) (hAc : ContinuousOn A (Icc 0 b))
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAsp : ∀ t ∈ Ioo 0 b, ∀ x, x ≠ 0 → 0 < RCLike.re ⟪x, A t x⟫_ℂ)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    crossingCount V α (Ioo 0 b) < ⊤ ∧
      ∀ m : ℕ, (m : ℕ∞) ≤ crossingCount V α (Ioo 0 b) →
        ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (A t) := by sorry
