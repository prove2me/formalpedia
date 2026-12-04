-- Prove2me | Theorems.hex_46.hex_c1.Thm_PositivityTheory_jumpWindows_AveragingProjection_continuous_avg
-- name    : PositivityTheory.jumpWindows.AveragingProjection.continuous_avg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:37.735866+00:00
-- url     : https://prove2.me/theorems/46c181d5-e942-5994-97c6-a0c5e1296cf4
-- title:
--   Averaging Projection: continuous avg
-- statement:
--   The Averaging Projection construction uses the continuous avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/AveragingProjection.lean#L49-L56

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_97.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_AveragingProjection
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
open PositivityTheory.jumpWindows.AveragingProjection
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

theorem PositivityTheory.jumpWindows.AveragingProjection.continuous_avg {X : Type} [TopologicalSpace X] (Γ : AddSubgroup G) {u : G → X} (hu : Continuous u) :
    Continuous fun φ : X →ᵇ ℂ => avg Γ (fun x => φ (u x)) := by sorry
