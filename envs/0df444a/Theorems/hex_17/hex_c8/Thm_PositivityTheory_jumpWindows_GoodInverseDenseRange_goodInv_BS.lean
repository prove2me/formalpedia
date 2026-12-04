-- Prove2me | Theorems.hex_17.hex_c8.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_goodInv_BS
-- name    : PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_BS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:21:57.334974+00:00
-- url     : https://prove2.me/theorems/17c8d4f8-10d8-5c38-87ba-d958f33862fc
-- title:
--   Good Inverse Dense Range: good Inv BS
-- statement:
--   The Good Inverse Dense Range construction uses the good Inv BS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L131-L132

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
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
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem PositivityTheory.jumpWindows.GoodInverseDenseRange.goodInv_BS (S : Finset (Pl E)) : GoodInv (BS S) := by sorry
