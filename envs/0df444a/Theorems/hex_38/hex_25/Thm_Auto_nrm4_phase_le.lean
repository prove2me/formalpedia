-- Prove2me | Theorems.hex_38.hex_25.Thm_Auto_nrm4_phase_le
-- name    : Auto.nrm4_phase_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:34:22.304843+00:00
-- url     : https://prove2.me/theorems/3825b200-664f-5985-921c-bd385c2fc439
-- title:
--   Auto: nrm4 phase le
-- statement:
--   Pointwise Cauchy-Schwarz gives `‖∑ c_n f_n‖_4 ≤ √N ‖S‖_4`, so the constant of
--   Section 2 is finite.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1289-L1326
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1289-L1326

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

theorem Auto.nrm4_phase_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    nrm4 μ (fun x ↦ ∑ n, c n * f n x) ≤ Real.sqrt N * nrmS μ f := by sorry
