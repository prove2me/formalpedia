-- Prove2me | Theorems.hex_1a.hex_0b.Thm_Auto_bestConst_le
-- name    : Auto.bestConst_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:08:40.623475+00:00
-- url     : https://prove2.me/theorems/1a0b98f7-7a5a-558e-bd9f-4af811fa282d
-- title:
--   Auto: best Const le
-- statement:
--   Solving the quadratic: `M ≤ (1 + 2 A_N^2) ‖S‖_4`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2683-L2694
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2683-L2694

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

theorem Auto.bestConst_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    bestConst μ f ≤ (1 + 2 * hilbertKernelL1 N ^ 2) * nrmS μ f := by sorry
