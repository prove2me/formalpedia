-- Prove2me | Theorems.hex_37.hex_5d.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Ylift__mapL_3d7e126070a4
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Ylift__mapL_3d7e126070a4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:35:51.887409+00:00
-- url     : https://prove2.me/theorems/375dc487-e83b-543d-b964-8f649974120d
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut Ylift  map L 3d7e126070a4: P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut Ylift  map L 3d7e126070a4
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut Ylift  map L 3d7e126070a4 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Bwd Beta Cut Ylift  map L 3d7e126070a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaT.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBetaT.lean#L41-L44

import Mathlib
import Definitions.hex_f6.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBeta
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_8b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaT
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaCut
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (β : S.V ≃ₗ[E] S.V) (hβ : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) {T T' : E}
include hβ

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Ylift__mapL_3d7e126070a4 (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') :
    Ylift' (Formalism.HermitianLatticesTheory.gmap β Λ) (mapL β hβ F) (mapL β hβ F') = (Ylift' Λ F F').map (β : S.V →ₗ[E] S.V) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«BwdBetaCut».«Ylift'_mapL» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Ylift__mapL_3d7e126070a4
