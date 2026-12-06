-- Prove2me | Theorems.hex_30.hex_d0.Thm_PositivityTheory_jumpWindows_local_group_averaging_tensor
-- name    : PositivityTheory.jumpWindows.local_group_averaging_tensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:15:07.207119+00:00
-- url     : https://prove2.me/theorems/30d0166a-d53d-5240-800e-a6fe4c4f2bc0
-- title:
--   jump Windows: local group averaging tensor
-- statement:
--   The jump Windows construction uses the local group averaging tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WhittakerFunctional.lean#L105-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/WhittakerFunctional.lean#L105-L121

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_57.hex_62.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerFunctional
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
open GlobalTheory.CuspRep.Generic
open PositivityTheory PositivityTheory.jumpWindows

theorem PositivityTheory.jumpWindows.local_group_averaging_tensor : G5 := by sorry
