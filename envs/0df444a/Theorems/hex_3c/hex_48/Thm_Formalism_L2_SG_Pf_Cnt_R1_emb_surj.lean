-- Prove2me | Theorems.hex_3c.hex_48.Thm_Formalism_L2_SG_Pf_Cnt_R1_emb_surj
-- name    : Formalism.L2.SG.Pf.Cnt.R1.emb_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:59:58.682046+00:00
-- url     : https://prove2.me/theorems/3c489940-f75a-5032-9e1d-02ac141e32fc
-- title:
--   R1: emb surj
-- statement:
--   The R1 construction uses the emb surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TotallyPositiveAll.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/TotallyPositiveAll.lean#L13-L37

import Definitions.hex_2f.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DetNeOfTotPos
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_b4.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TotallyPositiveAll
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.S
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R1
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.Cnt.R1.emb_surj (D : Formalism.BasicNotions.D7) : Function.Surjective D.host.emb := by sorry
