-- Prove2me | Theorems.hex_23.hex_92.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_spanOm_holds
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.spanOm_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:48.454266+00:00
-- url     : https://prove2.me/theorems/23924974-a7e8-5415-869a-5272f48a7b93
-- title:
--   FStar: span Om holds
-- statement:
--   The FStar construction uses the span Om holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SpanOmHolds.lean#L15-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SpanOmHolds.lean#L15-L73

import Mathlib
import Definitions.hex_b8.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OmegaHermitianZ
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SpanOmHolds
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open SpanOmPf

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.spanOm_holds (D : Formalism.BasicNotions.D7) : SpanOm D := by sorry
