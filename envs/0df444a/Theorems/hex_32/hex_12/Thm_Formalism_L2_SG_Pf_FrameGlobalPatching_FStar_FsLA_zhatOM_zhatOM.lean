-- Prove2me | Theorems.hex_32.hex_12.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_zhatOM_zhatOM
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.zhatOM_zhatOM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:30:56.36866+00:00
-- url     : https://prove2.me/theorems/3212ec12-4d65-5c8a-b4fb-833124ac53cf
-- title:
--   Fs LA: zhat OM zhat OM
-- statement:
--   The Fs LA construction uses the zhat OM zhat OM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarMinors.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarMinors.lean#L48-L51

import Mathlib
import Definitions.hex_2d.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrame
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.zhatOM_zhatOM {r : ℕ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : ZhatOM (ZhatOM X) = X := by sorry
