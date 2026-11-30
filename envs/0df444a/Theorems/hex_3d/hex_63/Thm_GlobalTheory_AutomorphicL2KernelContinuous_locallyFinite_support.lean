-- Prove2me | Theorems.hex_3d.hex_63.Thm_GlobalTheory_AutomorphicL2KernelContinuous_locallyFinite_support
-- name    : GlobalTheory.AutomorphicL2KernelContinuous.locallyFinite_support
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:28:39.684953+00:00
-- url     : https://prove2.me/theorems/3d637f91-372b-5518-8486-d6514ec443e7
-- title:
--   Automorphic L2 Kernel Continuous: locally Finite support
-- statement:
--   The Automorphic L2 Kernel Continuous construction uses the locally Finite support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelLocallyFiniteContinuous.lean#L18-L25

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLocallyFiniteContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary Topology
open GlobalTheory GlobalTheory.AutomorphicL2KernelContinuous
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {Γ : Subgroup G} [DiscreteTopology Γ] {f : G → ℂ}

theorem GlobalTheory.AutomorphicL2KernelContinuous.locallyFinite_support [LocallyCompactSpace G] (hc : HasCompactSupport f) :
    LocallyFinite fun γ : Γ => Function.support fun p : G × G => f (p.1⁻¹ * γ * p.2) := by sorry
