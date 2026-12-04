-- Prove2me | Theorems.hex_0e.hex_ac.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Uniq_lattice_flag_relation_trans
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.lattice_flag_relation_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:58:20.427485+00:00
-- url     : https://prove2.me/theorems/0eac33b1-ad05-59d7-82ce-ca4ee358bd52
-- title:
--   Uniq: lattice flag relation trans
-- statement:
--   The Uniq construction uses the lattice flag relation trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L355-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarUniq.lean#L355-L359

import Definitions.hex_d1.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentFrameFixers
import Definitions.hex_3b.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarUniq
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.AtPt Matrix Polynomial
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.Uniq.lattice_flag_relation_trans {T' : D.host.E} {Λ : Submodule (𝓞 D.host.E) (VS D).V} {A B C : LFlag (VS D) D.R.rS T'}
    (h1 : NilradicalFlagMoved F0 Λ A B) (h2 : NilradicalFlagMoved F0 Λ B C) : NilradicalFlagMoved F0 Λ A C := by sorry
