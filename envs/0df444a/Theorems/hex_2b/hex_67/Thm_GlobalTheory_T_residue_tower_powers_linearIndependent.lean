-- Prove2me | Theorems.hex_2b.hex_67.Thm_GlobalTheory_T_residue_tower_powers_linearIndependent
-- name    : GlobalTheory.T.residue_tower_powers_linearIndependent
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:20.680072+00:00
-- url     : https://prove2.me/theorems/2b6728f2-df78-5e5d-b6c3-a4d60fc15b2f
-- title:
--   T: residue tower powers linear Independent
-- statement:
--   The T construction uses the residue tower powers linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueTowerPowersLinearIndependentStatement.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueTowerPowersLinearIndependentStatement.lean#L7-L14

import Mathlib
import Definitions.hex_3e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueTowerPowersLinearIndependent
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_44.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueTowerPowersLinearIndependentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residue_tower_powers_linearIndependent : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ E : Subfield Ω, Set.range (algebraMap (O0 p) Ω) ⊆ (E : Set Ω) →
  (∀ y ∈ E, IsInt p y →
    ¬ ∃ m : ℕ, 0 < m ∧ IsInt p ((y ^ p - algebraMap (O0 p) Ω (qO p)) ^ m / (p : Ω))) →
  ∀ (T : Tower p Ω) (N : ℕ) (d : ℕ → Ω), (∀ j < p ^ N, d j ∈ E ∧ IsInt p (d j)) →
  (∃ m : ℕ, 0 < m ∧ IsInt p ((∑ j ∈ Finset.range (p ^ N), d j * T.qq N ^ j) ^ m / (p : Ω))) →
  ∀ j < p ^ N, ∃ m : ℕ, 0 < m ∧ IsInt p (d j ^ m / (p : Ω)) := by sorry
