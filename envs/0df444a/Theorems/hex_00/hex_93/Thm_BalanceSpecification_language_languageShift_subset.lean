-- Prove2me | Theorems.hex_00.hex_93.Thm_BalanceSpecification_language_languageShift_subset
-- name    : BalanceSpecification.language_languageShift_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:08:24.967712+00:00
-- url     : https://prove2.me/theorems/0093c4ea-f7a1-4a68-aeeb-91a68bf51e43
-- title:
--   Balance Specification: language language Shift subset
-- statement:
--   The Balance Specification construction uses the language language Shift subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FactorialEntropy.lean#L79-L82
-- source:
--   https://github.com/pseudorandom/balance_and_specification/blob/62771ced95e6f431064d40780b623362263ae9e4/BalanceSpecificaton/FactorialEntropy.lean#L79-L82

module
public import Definitions.hex_cb.hex_6f.Def_BalanceSpecificaton_Forbidden
public import Definitions.hex_ba.hex_e2.Def_BalanceSpecificaton_Counting
public import Definitions.hex_35.hex_a4.Def_BalanceSpecificaton_TilingBounds
public import Definitions.hex_a1.hex_ca.Def_BalanceSpecificaton_Entropy
public import Definitions.hex_9c.hex_6a.Def_BalanceSpecificaton_GrowthTiling
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
public import Definitions.hex_52.hex_c2.Def_BalanceSpecificaton_FactorialEntropy
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped ENNReal
open BalanceSpecification
variable {A : Type*}
variable [TopologicalSpace A] [DiscreteTopology A]

theorem BalanceSpecification.language_languageShift_subset (L : Set (Word A)) : language (languageShift L) ⊆ L := by sorry
