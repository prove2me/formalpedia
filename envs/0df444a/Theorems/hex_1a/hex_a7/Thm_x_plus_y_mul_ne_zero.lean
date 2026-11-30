-- Prove2me | Theorems.hex_1a.hex_a7.Thm_x_plus_y_mul_ne_zero
-- name    : x_plus_y_mul_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:13:04.430668+00:00
-- url     : https://prove2.me/theorems/1aa73395-ee59-4bb4-8765-6e28e1e60dcc
-- title:
--   x plus y mul ne zero: x plus y mul ne zero
-- statement:
--   The x plus y mul ne zero construction uses the x plus y mul ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/CaseII/InductionStep.lean#L84-L95
-- source:
--   https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/CaseII/InductionStep.lean#L84-L95

module
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.ClassGroup.Basic
public import Definitions.hex_f3.hex_77.Def_FltRegular_CaseII_AuxLemmas
public import Definitions.hex_a0.hex_59.Def_FltRegular_NumberTheory_Cyclotomic_MoreLemmas
public import Definitions.hex_a4.hex_29.Def_FltRegular_NumberTheory_Cyclotomic_UnitLemmas
public import Definitions.hex_f9.hex_1f.Def_FltRegular_NumberTheory_KummersLemma_KummersLemma
public import Definitions.hex_ca.hex_7c.Def_FltRegular_CaseII_InductionStep
set_option autoImplicit false
@[expose] public section
public section
open scoped nonZeroDivisors NumberField
open Polynomial IsCyclotomicExtension.Rat
attribute [local implicit_reducible] integralClosure NumberField.RingOfIntegers
variable {K : Type} {p : ℕ} [NeZero p] [Field K] [NumberField K] (hp : p ≠ 2)
variable {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x y z : 𝓞 K} {ε : (𝓞 K)ˣ}
local notation3 "π" => hζ.toInteger - 1
local notation3 "𝔭" => Ideal.span {π}
local notation3 "𝔦" η => Ideal.span {(x + y * η : 𝓞 K)}
local notation3 "𝔵" => Ideal.span {x}
local notation3 "𝔶" => Ideal.span {y}
local notation3 "𝔷" => Ideal.span {z}
variable {m : ℕ} (e : x ^ p + y ^ p = ε * ((hζ.toInteger - 1) ^ (m + 1) * z) ^ p)
variable (hy : ¬ hζ.toInteger - 1 ∣ y) (hz : ¬ hζ.toInteger - 1 ∣ z)
variable (η : nthRootsFinset p (1 : 𝓞 K))
local notation3 "𝔪" => gcd 𝔵 𝔶
variable [hpri : Fact p.Prime]
include hp hζ e hz
omit [NumberField K]

theorem x_plus_y_mul_ne_zero : x + y * η ≠ 0 := by sorry
