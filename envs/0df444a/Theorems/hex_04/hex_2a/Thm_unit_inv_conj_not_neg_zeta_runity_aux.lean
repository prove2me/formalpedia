-- Prove2me | Theorems.hex_04.hex_2a.Thm_unit_inv_conj_not_neg_zeta_runity_aux
-- name    : unit_inv_conj_not_neg_zeta_runity_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:35:27.154968+00:00
-- url     : https://prove2.me/theorems/042abd7f-5c74-4c64-a0ee-3096aa61a664
-- title:
--   unit inv conj not neg zeta runity aux: unit inv conj not neg zeta runity aux
-- statement:
--   The unit inv conj not neg zeta runity aux construction uses the unit inv conj not neg zeta runity aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/flt-regular/blob/69c70f28505f8431496e0cf4b158b97b1863cced/FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean#L51-L60

module
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Definitions.hex_a0.hex_59.Def_FltRegular_NumberTheory_Cyclotomic_MoreLemmas
public import Definitions.hex_a4.hex_29.Def_FltRegular_NumberTheory_Cyclotomic_UnitLemmas
set_option autoImplicit false
@[expose] public section
public section
variable {p : ℕ} [NeZero p] {K : Type*} [Field K]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ p)
open scoped nonZeroDivisors NumberField
open IsCyclotomicExtension NumberField Polynomial IsCMField
noncomputable section
local notation3 "η" => (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
set_option quotPrecheck false
local notation "I" => (Ideal.span ({(η - 1 : 𝓞 K)} : Set (𝓞 K)) : Ideal (𝓞 K))
variable [NumberField K] [IsCyclotomicExtension {p} ℚ K]

theorem unit_inv_conj_not_neg_zeta_runity_aux (u : (𝓞 K)ˣ) [Fact (p.Prime)] (hp : 2 < p) :
    haveI := IsCyclotomicExtension.Rat.isCMField (S := {p}) K ⟨p, rfl, hp⟩
    algebraMap (𝓞 K) (𝓞 K ⧸ I) (unitsMulComplexConjInv K u).1 = 1 := by sorry
