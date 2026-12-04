-- Prove2me | Theorems.hex_34.hex_f0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprND_gram_pair_ne
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND.gram_pair_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:49:33.238559+00:00
-- url     : https://prove2.me/theorems/34f012ab-2bba-5d95-9e39-c666a97de4db
-- title:
--   Lpr ND: gram pair ne
-- statement:
--   The Lpr ND construction uses the gram pair ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L67-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfD.lean#L67-L104

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Definitions.hex_b1.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfH
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc.HermSp.LprU
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.LprND.gram_pair_ne {T T' : D.host.E} (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Submodule.IsLattice D.host.E Λ)
    (F : LFlag (VS D) D.R.rS T) (F'' : LFlag (VS D) D.R.rS T') (hzF : F.zt = F.fl.z) (hG : Gflag F.fl F''.fl ≠ 0)
    (w : Fin (D.R.rS + 1) ⊕ Fin (D.R.rS + 1) → (VS D).V)
    (hw : Submodule.span D.host.E (Set.range w) =
      Submodule.span D.host.E (Set.range (Sum.elim F.fl.fvec F''.fl.fvec))) : (gramW w).det ≠ 0 := by sorry
