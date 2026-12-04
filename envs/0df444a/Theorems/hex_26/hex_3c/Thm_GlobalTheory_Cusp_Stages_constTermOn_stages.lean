-- Prove2me | Theorems.hex_26.hex_3c.Thm_GlobalTheory_Cusp_Stages_constTermOn_stages
-- name    : GlobalTheory.Cusp.Stages.constTermOn_stages
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:23:00.894564+00:00
-- url     : https://prove2.me/theorems/263cd935-78df-5210-90d0-3c310d9a022d
-- title:
--   Stages: const Term On stages
-- statement:
--   The Stages construction uses the const Term On stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L158-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L158-L181

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N N' : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
  [LocallyCompactSpace N']

theorem GlobalTheory.Cusp.Stages.constTermOn_stages (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (Γ N N' : Subgroup G) [DiscreteTopology Γ] [LocallyCompactSpace N] [LocallyCompactSpace N'] (hle : N' ≤ N)
    (hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N') (hc : Cocompact Γ N) (hc' : Cocompact Γ N') (φ : G → ℂ)
    (hφ : LeftInv Γ φ) (hφc : Continuous φ) (x : G) :
    constTermOn Γ N φ x = constTermOn Γ N (constTermOn Γ N' φ) x := by sorry
