-- Prove2me | Theorems.hex_14.hex_06.Thm_Formalism_L2_SG_Pf_NcVal_VolOrdW_sumU
-- name    : Formalism.L2.SG.Pf.NcVal.VolOrdW.sumU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:26.02686+00:00
-- url     : https://prove2.me/theorems/1406a6a5-05fa-5087-9c1f-098c4ef7820b
-- title:
--   Vol Ord W: sum U
-- statement:
--   The Vol Ord W construction uses the sum U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdA.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcValVolOrdA.lean#L195-L208

import Mathlib
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_6b.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolOrdW

theorem Formalism.L2.SG.Pf.NcVal.VolOrdW.sumU (r : ℕ) :
    ∑ q : UIdx r, (1 - 2 * (((q.1.2 : ℕ) : ℝ) - ((q.1.1 : ℕ) : ℝ))) =
      ((r : ℝ) ^ 2 + r) / 2 - (r : ℝ) * (r + 1) * (r + 2) / 3 := by sorry
