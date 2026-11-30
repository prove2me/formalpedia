-- Prove2me | Theorems.hex_24.hex_cd.Thm_Auto_page9_swap
-- name    : Auto.page9_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:00.190132+00:00
-- url     : https://prove2.me/theorems/24cd4db9-f1e0-59ae-8973-0b165df71b1f
-- title:
--   Auto: page9 swap
-- statement:
--   **The page 9 pairing**: `∫ H^2 = ∫₀¹ K(θ) (∫ H V(θ)) dθ`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2279-L2283
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2279-L2283

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.page9_swap {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ x, bigH f x ^ 2 ∂μ)
      = ∫ θ in (0:ℝ)..1, hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ := by sorry
