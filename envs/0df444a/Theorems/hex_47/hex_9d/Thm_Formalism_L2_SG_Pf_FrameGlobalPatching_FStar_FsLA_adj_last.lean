-- Prove2me | Theorems.hex_47.hex_9d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_adj_last
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.adj_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:49:48.877908+00:00
-- url     : https://prove2.me/theorems/479d6629-a48c-5d20-a591-5c0791ce1a31
-- title:
--   Fs LA: adj last
-- statement:
--   The Fs LA construction uses the adj last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L59-L65

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
import Theorems.hex_f4.hex_54.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_adj_last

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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.adj_last {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    A.adjugate (Fin.last r) (Fin.last r) = leadMinorE A r := by sorry
