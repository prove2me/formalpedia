-- Prove2me | Theorems.hex_30.hex_5b.Thm_Formalism_L2_SG_NGCut_rowNGC_of_rest
-- name    : Formalism.L2.SG.NGCut.rowNGC_of_rest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:47:13.600155+00:00
-- url     : https://prove2.me/theorems/305b4e7e-cd9e-50fd-9580-a749fe99c991
-- title:
--   NGCut: row NGC of rest
-- statement:
--   The NGCut construction uses the row NGC of rest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepHeightOfNormOne.lean#L225-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/StepHeightOfNormOne.lean#L225-L227

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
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
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.NGCut.rowNGC_of_rest (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hB : StepConstants) (hE : CorankOneEquivalence) (hN : StepNormals)
    (hP : StepPoints) (hH : StepHeight) (hA : StepAnalytic) : RowNGC := by sorry
