-- Prove2me | Theorems.hex_18.hex_75.Thm_GlobalTheory_K5_ResidueIndep_residue_indep
-- name    : GlobalTheory.K5.ResidueIndep.residue_indep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:48:12.326132+00:00
-- url     : https://prove2.me/theorems/1875a389-c5aa-5152-b6af-52f8a3931483
-- title:
--   Residue Indep: residue indep
-- statement:
--   The Residue Indep construction uses the residue indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueTowerPowersLinearIndependent.lean#L121-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueTowerPowersLinearIndependent.lean#L121-L182

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_05.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnitStatement
import Definitions.hex_3e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueTowerPowersLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ResidueIndep
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.ResidueIndep.residue_indep : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ E : Subfield Ω, Set.range (algebraMap (O0 p) Ω) ⊆ (E : Set Ω) →
  (∀ y ∈ E, IsInt p y →
    ¬ ∃ m : ℕ, 0 < m ∧ IsInt p ((y ^ p - algebraMap (O0 p) Ω (qO p)) ^ m / (p : Ω))) →
  ∀ (T : Tower p Ω) (N : ℕ) (d : ℕ → Ω), (∀ j < p ^ N, d j ∈ E ∧ IsInt p (d j)) →
  (∃ m : ℕ, 0 < m ∧ IsInt p ((∑ j ∈ Finset.range (p ^ N), d j * T.qq N ^ j) ^ m / (p : Ω))) →
  ∀ j < p ^ N, ∃ m : ℕ, 0 < m ∧ IsInt p (d j ^ m / (p : Ω)) := by sorry
