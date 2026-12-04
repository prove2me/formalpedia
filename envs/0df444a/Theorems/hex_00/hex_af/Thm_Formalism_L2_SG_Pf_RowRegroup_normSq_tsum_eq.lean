-- Prove2me | Theorems.hex_00.hex_af.Thm_Formalism_L2_SG_Pf_RowRegroup_normSq_tsum_eq
-- name    : Formalism.L2.SG.Pf.RowRegroup.normSq_tsum_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:42:50.409642+00:00
-- url     : https://prove2.me/theorems/00af5e8e-6cd0-5603-be83-8e2554a416b7
-- title:
--   Row Regroup: norm Sq tsum eq
-- statement:
--   The Row Regroup construction uses the norm Sq tsum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/Regroup.lean#L14-L36

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_0d.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Regroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowRegroup
variable {ι α Q E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem Formalism.L2.SG.Pf.RowRegroup.normSq_tsum_eq (w : α → E) (hw : Summable fun a => ‖w a‖) :
    Summable (fun y : α × α => (inner ℂ (w y.1) (w y.2)).re) ∧
      ‖∑' a, w a‖ ^ 2 = ∑' y : α × α, (inner ℂ (w y.1) (w y.2)).re := by sorry
