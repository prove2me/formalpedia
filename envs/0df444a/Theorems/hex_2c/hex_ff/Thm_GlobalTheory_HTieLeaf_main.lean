-- Prove2me | Theorems.hex_2c.hex_ff.Thm_GlobalTheory_HTieLeaf_main
-- name    : GlobalTheory.HTieLeaf.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:09:32.804216+00:00
-- url     : https://prove2.me/theorems/2cff1229-fc49-54b5-a204-fb0b7bb68a5d
-- title:
--   HTie Leaf: main
-- statement:
--   The HTie Leaf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentLocalIdentityFamiliesLemmaH.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentLocalIdentityFamiliesLemmaH.lean#L9-L10

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HtDelta
import Definitions.hex_b5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProductStatement
import Definitions.hex_de.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPowerStatement
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaH
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_28.hex_98.Thm_GlobalTheory_HTThetaLeaf_main
import Theorems.hex_61.hex_e4.Thm_GlobalTheory_TypeUnifProd_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_e7.hex_ab.Thm_PI_TrDualLocW_main
import Theorems.hex_0b.hex_16.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTieLeaf

theorem GlobalTheory.HTieLeaf.main : Formalism.L2.SG.FamDefs.HTie := by sorry
