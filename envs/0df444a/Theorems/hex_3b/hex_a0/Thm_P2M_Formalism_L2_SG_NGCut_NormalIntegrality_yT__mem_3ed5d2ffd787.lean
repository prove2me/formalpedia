-- Prove2me | Theorems.hex_3b.hex_a0.Thm_P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__mem_3ed5d2ffd787
-- name    : P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__mem_3ed5d2ffd787
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:42:29.746034+00:00
-- url     : https://prove2.me/theorems/3ba066df-53b7-5899-ab80-b10d716a810c
-- title:
--   P2 M Formalism L2 SG NGCut Normal Integrality y T  mem 3ed5d2ffd787: P2 M Formalism L2 SG NGCut Normal Integrality y T  mem 3ed5d2ffd787
-- statement:
--   The P2 M Formalism L2 SG NGCut Normal Integrality y T  mem 3ed5d2ffd787 construction uses the P2 M Formalism L2 SG NGCut Normal Integrality y T  mem 3ed5d2ffd787 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FramesMem.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FramesMem.lean#L35-L44

import Mathlib
import Definitions.hex_62.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AbsNormTG
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_6c.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FramesMem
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}

theorem P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__mem_3ed5d2ffd787 (t : TauC Y u u') : NormalVectorPairings.yT' Y u u' t ∈ t.lam' := by sorry

alias «Formalism».«L2».«SG».«NGCut».«NormalIntegrality».«yT'_mem» := P2M_Formalism_L2_SG_NGCut_NormalIntegrality_yT__mem_3ed5d2ffd787
