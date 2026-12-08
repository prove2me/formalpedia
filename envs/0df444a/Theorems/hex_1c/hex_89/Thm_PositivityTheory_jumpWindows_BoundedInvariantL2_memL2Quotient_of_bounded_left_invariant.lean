-- Prove2me | Theorems.hex_1c.hex_89.Thm_PositivityTheory_jumpWindows_BoundedInvariantL2_memL2Quotient_of_bounded_left_invariant
-- name    : PositivityTheory.jumpWindows.BoundedInvariantL2.memL2Quotient_of_bounded_left_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:21:52.077911+00:00
-- url     : https://prove2.me/theorems/1c89cf27-eecf-51d0-9ba4-89fee265a41a
-- title:
--   Bounded Invariant L2: mem L2 Quotient of bounded left invariant
-- statement:
--   The Bounded Invariant L2 construction uses the mem L2 Quotient of bounded left invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BoundedInvariantL2.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/BoundedInvariantL2.lean#L16-L19

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_93.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BoundedInvariantL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.BoundedInvariantL2
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [μ.IsMulLeftInvariant]

theorem PositivityTheory.jumpWindows.BoundedInvariantL2.memL2Quotient_of_bounded_left_invariant [IsFiniteMeasure (quotMeasure Γ μ)] (φ : G →ᵇ ℂ) (h : LeftInv Γ φ) : MemL2Quotient Γ μ φ := by sorry
