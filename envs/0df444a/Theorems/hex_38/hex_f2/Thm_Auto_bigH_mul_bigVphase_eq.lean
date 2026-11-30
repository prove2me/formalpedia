-- Prove2me | Theorems.hex_38.hex_f2.Thm_Auto_bigH_mul_bigVphase_eq
-- name    : Auto.bigH_mul_bigVphase_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:09:52.052895+00:00
-- url     : https://prove2.me/theorems/38f2500d-08c6-5b8b-bd72-84965e7950b1
-- title:
--   Auto: big H mul big Vphase eq
-- statement:
--   The pointwise expansion of `H(x) V(θ,x)`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2102-L2115
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2102-L2115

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

theorem Auto.bigH_mul_bigVphase_eq {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    bigH f x * bigVphase f θ x
      = ∑ i : Fin N, ∑ j : Fin N, -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
          (eZ ((i : ℤ) - (j : ℤ)) θ *
            (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im := by sorry
