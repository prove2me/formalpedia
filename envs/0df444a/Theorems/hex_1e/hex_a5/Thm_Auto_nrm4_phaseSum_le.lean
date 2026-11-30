-- Prove2me | Theorems.hex_1e.hex_a5.Thm_Auto_nrm4_phaseSum_le
-- name    : Auto.nrm4_phaseSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:07.647994+00:00
-- url     : https://prove2.me/theorems/1ea5a314-2eeb-4405-8da9-d116f3ad4ed0
-- title:
--   Auto: nrm4 phase Sum le
-- statement:
--   The phase-modulated sum is one of the competitors, so it is bounded by the constant.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1356-L1359
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1356-L1359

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

theorem Auto.nrm4_phaseSum_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (θ : ℝ) :
    nrm4 μ (phaseSum f θ) ≤ bestConst μ f := by sorry
