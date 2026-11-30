-- Prove2me | Theorems.hex_2d.hex_57.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:16.972745+00:00
-- url     : https://prove2.me/theorems/2d57580c-cd4b-5c5b-a230-8fbdb1545f8b
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd NA orth X  e3ece739d372: P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd NA orth X  e3ece739d372
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd NA orth X  e3ece739d372 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd NA orth X  e3ece739d372 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNC.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdNC.lean#L18-L19

import Mathlib
import Definitions.hex_9f.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNB
import Definitions.hex_83.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdNA
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372 {X : Submodule E S.V} {u x : S.V} (hu : u ∈ orth S X) (hx : x ∈ X) : S.hT u x = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BwdNA».«orth_X'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNA_orth_X__e3ece739d372
