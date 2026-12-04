-- Prove2me | Theorems.hex_1a.hex_28.Thm_P2M_Formalism_L2_SG_Pf_ThSomePf_isLo_of_uni__5e8842201994
-- name    : P2M_Formalism_L2_SG_Pf_ThSomePf_isLo_of_uni__5e8842201994
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:45.395739+00:00
-- url     : https://prove2.me/theorems/1a283c8a-bbde-5966-8bb4-4776d8642a10
-- title:
--   P2 M Formalism L2 SG Pf Th Some Pf is Lo of uni  5e8842201994: P2 M Formalism L2 SG Pf Th Some Pf is Lo of uni  5e8842201994
-- statement:
--   The P2 M Formalism L2 SG Pf Th Some Pf is Lo of uni  5e8842201994 construction uses the P2 M Formalism L2 SG Pf Th Some Pf is Lo of uni  5e8842201994 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L671-L672
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThSomePf.lean#L671-L672

import Mathlib
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_d4.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThSomePf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThSomePf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.LocUnramB Formalism.L2.SG.TermLoc
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}

theorem P2M_Formalism_L2_SG_Pf_ThSomePf_isLo_of_uni__5e8842201994 {K : Type} [CommRing K] {n : ℕ} {L : Matrix (Fin n) (Fin n) K} (h : IsLoUni L) : IsLo L := by sorry

alias «Formalism».«L2».«SG».«Pf».«ThSomePf».«isLo_of_uni'» := P2M_Formalism_L2_SG_Pf_ThSomePf_isLo_of_uni__5e8842201994
