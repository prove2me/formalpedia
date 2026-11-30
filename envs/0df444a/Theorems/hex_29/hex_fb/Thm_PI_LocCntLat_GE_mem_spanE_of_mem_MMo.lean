-- Prove2me | Theorems.hex_29.hex_fb.Thm_PI_LocCntLat_GE_mem_spanE_of_mem_MMo
-- name    : PI.LocCntLat.GE.mem_spanE_of_mem_MMo
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:14.981872+00:00
-- url     : https://prove2.me/theorems/29fbbe4d-0ccb-56d1-bfb9-a57eaa7fee52
-- title:
--   GE: mem span E of mem MMo
-- statement:
--   The GE construction uses the mem span E of mem MMo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L65-L68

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

theorem PI.LocCntLat.GE.mem_spanE_of_mem_MMo (H : HermSp M V) {r : ℕ} (t : Term V M r) {m : V} (hm : m ∈ MMo H t) :
    m ∈ Submodule.span E (Set.range (H.MMfam t)) := by sorry
