-- Prove2me | Theorems.hex_28.hex_98.Thm_GlobalTheory_HTThetaLeaf_main
-- name    : GlobalTheory.HTThetaLeaf.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:30:51.447461+00:00
-- url     : https://prove2.me/theorems/2898a993-73a8-5360-befd-f9c708325423
-- title:
--   HTTheta Leaf: main
-- statement:
--   The HTTheta Leaf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductModulesTypeUniformisersEqPower.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductModulesTypeUniformisersEqPower.lean#L7-L9

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VENatEqZero
import Definitions.hex_fc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPower
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_61.hex_e4.Thm_GlobalTheory_TypeUnifProd_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTThetaLeaf

theorem GlobalTheory.HTThetaLeaf.main : Formalism.L2.SG.NGHTie.HTTheta := by sorry
