-- Prove2me | Theorems.hex_2b.hex_85.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_orbCut_all
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.orbCut_all
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:21.796999+00:00
-- url     : https://prove2.me/theorems/2b8554eb-4866-5ab2-ba3c-fdcd1292383d
-- title:
--   Loc Orb Sum Pf: orb Cut all
-- statement:
--   The Loc Orb Sum Pf construction uses the orb Cut all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumTop.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumTop.lean#L13-L17

import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_38.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumShift
import Definitions.hex_32.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbVal
import Definitions.hex_40.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.LsDatumB
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocOrbSumPf.orbCut_all {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E) (hOK : M.OK) {m : ℕ} (a : Loc.Pt E (m + 1)) (c : M.Cls m) : OrbCut M a c := by sorry
