-- Prove2me | Theorems.hex_26.hex_00.Thm_Auto_norm_signedSum_le
-- name    : Auto.norm_signedSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:32:46.419762+00:00
-- url     : https://prove2.me/theorems/26000d88-8c38-53ac-9b46-8d655254c820
-- title:
--   Auto: norm signed Sum le
-- statement:
--   The signed row vector is dominated by the kernel average of the phase-modulated sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1212-L1218
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1212-L1218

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
omit [MeasurableSpace α]

theorem Auto.norm_signedSum_le {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    ‖signedSum f m x‖
      ≤ ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ := by sorry
