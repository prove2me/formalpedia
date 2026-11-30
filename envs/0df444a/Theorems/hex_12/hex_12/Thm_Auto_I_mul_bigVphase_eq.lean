-- Prove2me | Theorems.hex_12.hex_12.Thm_Auto_I_mul_bigVphase_eq
-- name    : Auto.I_mul_bigVphase_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:11:30.315132+00:00
-- url     : https://prove2.me/theorems/12121856-767a-5493-b49e-1548fc247ff2
-- title:
--   Auto: I mul big Vphase eq
-- statement:
--   `i V(θ)` as a single signed trigonometric sum.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2909-L2968
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2909-L2968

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

theorem Auto.I_mul_bigVphase_eq {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    Complex.I * ((bigVphase f θ x : ℝ) : ℂ)
      = -∑ i : Fin N, ∑ j : Fin N,
          (((((i : ℤ) - (j : ℤ)).sign : ℝ)) : ℂ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))) := by sorry
