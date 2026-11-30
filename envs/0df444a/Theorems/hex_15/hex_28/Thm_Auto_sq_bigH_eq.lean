-- Prove2me | Theorems.hex_15.hex_28.Thm_Auto_sq_bigH_eq
-- name    : Auto.sq_bigH_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:36:34.10114+00:00
-- url     : https://prove2.me/theorems/152837ee-4a54-5687-a801-996ac081a67d
-- title:
--   Auto: sq big H eq
-- statement:
--   Pointwise form of the left-hand side of the page 9 pairing.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2133-L2179
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2133-L2179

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

theorem Auto.sq_bigH_eq {N : ℕ} (f : Fin N → α → ℂ) (x : α) :
    bigH f x ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ((((i : ℤ) - (j : ℤ)).sign : ℝ)) ^ 2 *
      (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x))).re := by sorry
