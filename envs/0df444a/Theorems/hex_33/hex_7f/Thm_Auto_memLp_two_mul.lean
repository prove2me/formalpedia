-- Prove2me | Theorems.hex_33.hex_7f.Thm_Auto_memLp_two_mul
-- name    : Auto.memLp_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:10.961269+00:00
-- url     : https://prove2.me/theorems/337f08c4-fe4d-5c21-b580-dc8ffc35ea24
-- title:
--   Auto: mem Lp two mul
-- statement:
--   A product of two members of `L^4` lies in `L^2`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L874-L876
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L874-L876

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

theorem Auto.memLp_two_mul {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    MemLp (fun x ↦ f i x * f j x) 2 μ := by sorry
