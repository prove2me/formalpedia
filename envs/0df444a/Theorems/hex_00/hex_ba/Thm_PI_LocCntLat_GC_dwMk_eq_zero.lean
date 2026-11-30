-- Prove2me | Theorems.hex_00.hex_ba.Thm_PI_LocCntLat_GC_dwMk_eq_zero
-- name    : PI.LocCntLat.GC.dwMk_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:43:18.38527+00:00
-- url     : https://prove2.me/theorems/00ba5f20-f563-5660-9698-2d4c0e336a59
-- title:
--   GC: dw Mk eq zero
-- statement:
--   The GC construction uses the dw Mk eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueConvPf.lean#L34-L37

import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Definitions.hex_58.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem PI.LocCntLat.GC.dwMk_eq_zero (H : HermSp M V) {r : ℕ} (t : Term V M r) (N : Submodule M.L.O V) (a : ↥(ThSharp H t N)) :
    dwMk H t N a = 0 ↔ (a : V) ∈ N := by sorry
