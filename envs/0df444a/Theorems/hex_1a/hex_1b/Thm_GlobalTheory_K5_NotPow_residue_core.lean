-- Prove2me | Theorems.hex_1a.hex_1b.Thm_GlobalTheory_K5_NotPow_residue_core
-- name    : GlobalTheory.K5.NotPow.residue_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:48.942787+00:00
-- url     : https://prove2.me/theorems/1a1b89aa-137a-51a0-93ad-b0049593f37f
-- title:
--   Not Pow: residue core
-- statement:
--   The Not Pow construction uses the residue core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterNotPowModMaximalIdealAdjoinAlgebra.lean#L15-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerParameterNotPowModMaximalIdealAdjoinAlgebra.lean#L15-L191

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePidSubalgebraDivPadicIntStatement
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorValuationPrimeDvdPowSubOfFinitePaStatement
import Definitions.hex_62.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsFieldAndPthRootsOfLocalAlgFrobeniusFixedStatement
import Definitions.hex_47.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivMemSubalgebraOfValuationLeOneOfUniformizerStatement
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerParameterNotPowModMaximalIdealAdjoinAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.NotPow

theorem GlobalTheory.K5.NotPow.residue_core : ∀ (p : ℕ) [Fact p.Prime] (O Ω : Type) [CommRing O] [Field Ω] [Algebra O Ω], (Ideal.span {(p : O)}).IsMaximal →
  ∀ (v : Valuation Ω NNReal), (∀ x : Ω, v x ≤ 1 ↔ IsIntegral O x) →
  ∀ (T : Finset Ω), (∀ t ∈ T, IsIntegral O t) → ∀ π ∈ Algebra.adjoin O (T : Set Ω), π ≠ 0 → v π < 1 →
  (p : Ω) / π ∈ Algebra.adjoin O (T : Set Ω) →
  ∀ f : ℕ, 0 < f → (∀ t ∈ T, (t ^ p ^ f - t) / π ∈ Algebra.adjoin O (T : Set Ω)) →
  (∀ x ∈ Algebra.adjoin O (T : Set Ω), v x < 1 → x / π ∈ Algebra.adjoin O (T : Set Ω)) ∧
  ∀ y ∈ Algebra.adjoin O (T : Set Ω), ∀ a : O, v (y ^ p - algebraMap O Ω a) < 1 → ∃ b : O, v (y - algebraMap O Ω b) < 1 := by sorry
