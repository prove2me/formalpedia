-- Prove2me | Theorems.hex_2b.hex_19.Thm_GlobalTheory_T_totallyBounded_sup_of_equicontinuous_invariant_tails
-- name    : GlobalTheory.T.totallyBounded_sup_of_equicontinuous_invariant_tails
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:31:18.500475+00:00
-- url     : https://prove2.me/theorems/2b19b6c4-d9a1-56d7-b496-25076a5ce1ee
-- title:
--   T: totally Bounded sup of equicontinuous invariant tails
-- statement:
--   The T construction uses the totally Bounded sup of equicontinuous invariant tails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotallyBoundedSupOfEquicontinuousInvariantTailsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotallyBoundedSupOfEquicontinuousInvariantTailsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTails
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTailsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.totallyBounded_sup_of_equicontinuous_invariant_tails : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (S B : Set G) (Φ : Set (G → ℂ)), (∀ φ ∈ Φ, ∀ s ∈ S, ∀ g, φ (s * g) = φ g) → (∀ φ ∈ Φ, ∀ g ∈ B, ‖φ g‖ ≤ 1) → (∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G), ∀ φ ∈ Φ, ∀ g ∈ B, ∀ u ∈ U, g * u ∈ B → ‖φ (g * u) - φ g‖ ≤ ε) → (∀ ε : ℝ, 0 < ε → ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g ∈ B, (∃ s ∈ S, s * g ∈ C) ∨ ∀ φ ∈ Φ, ‖φ g‖ ≤ ε) → ∀ ε : ℝ, 0 < ε → ∃ F : Finset (G → ℂ), ∀ φ ∈ Φ, ∃ ψ ∈ F, ∀ g ∈ B, ‖φ g - ψ g‖ ≤ ε := by sorry
