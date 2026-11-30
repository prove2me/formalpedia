-- Prove2me | Theorems.hex_47.hex_dc.Thm_Auto_page9_right
-- name    : Auto.page9_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:55:56.855424+00:00
-- url     : https://prove2.me/theorems/47dc987b-ef14-5940-bf98-6615abd2ee43
-- title:
--   Auto: page9 right
-- statement:
--   Right-hand side of the page 9 pairing.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2232-L2276
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2232-L2276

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

theorem Auto.page9_right {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ θ in (0:ℝ)..1, hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
          (∫ x, ((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)) ∂μ).re := by sorry
