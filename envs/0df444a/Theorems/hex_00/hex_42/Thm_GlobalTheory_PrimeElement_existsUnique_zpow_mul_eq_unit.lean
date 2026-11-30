-- Prove2me | Theorems.hex_00.hex_42.Thm_GlobalTheory_PrimeElement_existsUnique_zpow_mul_eq_unit
-- name    : GlobalTheory.PrimeElement.existsUnique_zpow_mul_eq_unit
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T12:09:59.931929+00:00
-- url     : https://prove2.me/theorems/0042b085-8a65-49ee-abe9-2e6de602a03d
-- title:
--   Prime Element: exists Unique zpow mul eq unit
-- statement:
--   The Prime Element construction uses the exists Unique zpow mul eq unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L158-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L158-L183

import Mathlib
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitAlgebraMapEqOfValuationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrimeElement
variable {R : Type*} [CommRing R] {π : R}

theorem GlobalTheory.PrimeElement.existsUnique_zpow_mul_eq_unit {S K : Type*} [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Field K] [Algebra S K] [IsFractionRing S K] {ϖ : S}
    (hϖ : Irreducible ϖ) {x : K} (hx : x ≠ 0) :
    ∃! a : ℤ, ∃ u : S, IsUnit u ∧ algebraMap S K u = algebraMap S K ϖ ^ a * x := by sorry
