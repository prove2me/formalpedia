-- Prove2me | Theorems.hex_28.hex_35.Thm_Auto_nrm4_sq_le
-- name    : Auto.nrm4_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:07:54.730665+00:00
-- url     : https://prove2.me/theorems/2835b6b2-3e89-5381-b948-45b04aa1ba80
-- title:
--   Auto: nrm4 sq le
-- statement:
--   `‖∑ f_n‖_4^2 ≤ ‖S‖_4^2 + 2 A_N^2 M ‖S‖_4`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2636-L2656
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2636-L2656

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

theorem Auto.nrm4_sq_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    nrm4 μ (fun x ↦ ∑ n, f n x) ^ 2
      ≤ nrmS μ f ^ 2
        + hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by sorry
