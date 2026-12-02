-- Prove2me | Theorems.hex_36.hex_28.Thm_UpperTheory_GalN_string_count
-- name    : UpperTheory.GalN.string_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:44:17.740518+00:00
-- url     : https://prove2.me/theorems/362876e5-c620-5c28-9ed7-18b027a26321
-- title:
--   Gal N: string count
-- statement:
--   The Gal N construction uses the string count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/RankOneOfLong.lean#L42-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/RankOneOfLong.lean#L42-L132

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong
import Theorems.hex_db.hex_4f.Thm_UpperTheory_GalN_RelA_sum
import Theorems.hex_74.hex_24.Thm_UpperTheory_GalN_RelW_sum
import Theorems.hex_07.hex_94.Thm_UpperTheory_Lit_Car_RelA_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory

theorem UpperTheory.GalN.string_count :
    ∀ (q t : ℕ) (L : List (ℕ × Multiset ℂ)) (Rw : Multiset ℂ) (c : ℂ), 1 < q → 1 ≤ t → ‖c‖ = 1 → (∀ x ∈ Rw, ‖x‖ < (q : ℝ) ^ (((t : ℝ) - 1) / 2)) → (∀ e ∈ L, 1 ≤ e.1 ∧ e.2 ≠ 0 ∧ (∀ α ∈ e.2, OpenB q α) ∧ (t ≤ e.1 → ∀ α ∈ e.2, ‖α‖ = 1)) → (L.map fun e => ((List.range e.1).map fun k => e.2.map (· * (q : ℂ) ^ (((((e.1 : ℝ) - 1) / 2 - (k : ℝ) : ℝ)) : ℂ))).sum).sum = Rw + ((List.range t).map fun k => ({c * (q : ℂ) ^ (((((t : ℝ) - 1) / 2 - (k : ℝ) : ℝ)) : ℂ)} : Multiset ℂ)).sum → (∃ e ∈ L, t ≤ e.1) ∧ ∀ e ∈ L, t ≤ e.1 → e.1 = t ∧ e.2 = {c} := by sorry
