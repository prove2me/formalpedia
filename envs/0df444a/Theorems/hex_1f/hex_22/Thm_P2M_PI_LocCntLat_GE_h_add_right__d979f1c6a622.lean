-- Prove2me | Theorems.hex_1f.hex_22.Thm_P2M_PI_LocCntLat_GE_h_add_right__d979f1c6a622
-- name    : P2M_PI_LocCntLat_GE_h_add_right__d979f1c6a622
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:39:54.301478+00:00
-- url     : https://prove2.me/theorems/1f2234e2-0350-565f-99ba-f529f42e13cb
-- title:
--   P2 M PI Loc Cnt Lat GE h add right  d979f1c6a622: P2 M PI Loc Cnt Lat GE h add right  d979f1c6a622
-- statement:
--   The P2 M PI Loc Cnt Lat GE h add right  d979f1c6a622 construction uses the P2 M PI Loc Cnt Lat GE h add right  d979f1c6a622 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L16-L17

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem P2M_PI_LocCntLat_GE_h_add_right__d979f1c6a622 (H : HermSp M V) (x y y' : V) : H.h x (y + y') = H.h x y + H.h x y' := by sorry

alias «PI».«LocCntLat».«GE».«h_add_right'» := P2M_PI_LocCntLat_GE_h_add_right__d979f1c6a622
