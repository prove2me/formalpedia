-- Prove2me | Theorems.hex_0a.hex_f4.Thm_Auto_bestConst_sq_le
-- name    : Auto.bestConst_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:08:24.443168+00:00
-- url     : https://prove2.me/theorems/0af418b3-4a2d-5f3d-bdb6-ffdb41366f2f
-- title:
--   Auto: best Const sq le
-- statement:
--   **The bootstrap inequality** `M^2 ≤ T^2 + 2 A_N^2 M T`, obtained by taking the
--   supremum over unimodular phase changes.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2660-L2680
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2660-L2680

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

theorem Auto.bestConst_sq_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    bestConst μ f ^ 2
      ≤ nrmS μ f ^ 2
        + hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by sorry
