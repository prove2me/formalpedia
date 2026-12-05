-- Prove2me | Theorems.hex_23.hex_4e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdN_zorth
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.bwdN_zorth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:55:51.723628+00:00
-- url     : https://prove2.me/theorems/234e1993-6f74-5905-b157-2ba916d13c14
-- title:
--   FStar: bwd N zorth
-- statement:
--   The FStar construction uses the bwd N zorth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdN.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdN.lean#L20-L25

import Mathlib
import Definitions.hex_96.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdNH
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_a9.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdN
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.bwdN_zorth : F0.z ∈ orth (VS D) (Xsp (lf D F0)) := by sorry
