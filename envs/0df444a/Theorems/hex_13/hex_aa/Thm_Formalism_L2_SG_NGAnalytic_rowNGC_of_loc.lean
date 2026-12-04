-- Prove2me | Theorems.hex_13.hex_aa.Thm_Formalism_L2_SG_NGAnalytic_rowNGC_of_loc
-- name    : Formalism.L2.SG.NGAnalytic.rowNGC_of_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:47:47.218794+00:00
-- url     : https://prove2.me/theorems/13aa99e7-7e1a-54f2-854b-cf4a567e3e67
-- title:
--   NGAnalytic: row NGC of loc
-- statement:
--   The NGAnalytic construction uses the row NGC of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L466-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGAnalytic.lean#L466-L468

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGAnalytic.rowNGC_of_loc (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hX : NondegenerateGramTuple) (hB : StepChoiceConstantsC) (hE : StepPinExists)
    (hT0 : StepTermVanish) (hL : StepLocPinnedC) (hT : StepThmBPinnedC) (hQ : CorankOneEquivalence) (hN : StepNormals)
    (hP : StepPoints) (hO : StepNormOne) : RowNGC := by sorry
