-- Prove2me | Theorems.hex_35.hex_cd.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_denseRange_mapGL
-- name    : PositivityTheory.jumpWindows.GoodInverseDenseRange.denseRange_mapGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:22:00.40146+00:00
-- url     : https://prove2.me/theorems/35cd3091-a29f-5de9-9a72-038b05ee5f47
-- title:
--   Good Inverse Dense Range: dense Range map GL
-- statement:
--   The Good Inverse Dense Range construction uses the dense Range map GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L59-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L59-L102

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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

theorem PositivityTheory.jumpWindows.GoodInverseDenseRange.denseRange_mapGL {K B : Type} [Field K] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (hB : GoodInv B) (j : K →+* B) (hj : DenseRange j) (a : ℕ) :
    DenseRange (GeneralLinearGroup.map j : GL (Fin a) K → GL (Fin a) B) := by sorry
