-- Prove2me | Theorems.hex_0b.hex_8b.Thm_Auto_integral_weight_bigVphase_eq
-- name    : Auto.integral_weight_bigVphase_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:19.559267+00:00
-- url     : https://prove2.me/theorems/0b8b6fc8-22dc-592c-89e1-71cacd44bb72
-- title:
--   Auto: integral weight big Vphase eq
-- statement:
--   The weighted pairing against `iV(θ)` expanded as a finite trigonometric sum. This is
--   the `θ`-dependence of the pairing made explicit, which is what gives its continuity.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3104-L3124
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L3104-L3124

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

theorem Auto.integral_weight_bigVphase_eq {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (W : α → ℂ)
    (hint : ∀ i j : Fin N, Integrable (fun x ↦ W x * (f i x * conj (f j x))) μ) (θ : ℝ) :
    (∫ x, W x * (Complex.I * ((bigVphase f θ x : ℝ) : ℂ)) ∂μ)
      = ∑ i : Fin N, ∑ j : Fin N,
          (-((((i : ℤ) - (j : ℤ)).sign : ℝ) : ℂ) * eZ ((i : ℤ) - (j : ℤ)) θ) *
            ∫ x, W x * (f i x * conj (f j x)) ∂μ := by sorry
