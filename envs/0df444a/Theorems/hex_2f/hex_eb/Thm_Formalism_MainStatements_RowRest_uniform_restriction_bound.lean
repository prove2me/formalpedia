-- Prove2me | Theorems.hex_2f.hex_eb.Thm_Formalism_MainStatements_RowRest_uniform_restriction_bound
-- name    : Formalism.MainStatements.RowRest.uniform_restriction_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:02:47.153513+00:00
-- url     : https://prove2.me/theorems/2febdf84-728f-56e8-a000-db00a3073333
-- title:
--   Row Rest: uniform restriction bound
-- statement:
--   The Row Rest construction uses the uniform restriction bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/Closed.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/UniformLocalFormulas/Closed.lean#L18-L18

import Definitions.hex_81.hex_c5.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_UniformRestrictionOfFiniteEnergy
import Definitions.hex_7d.hex_6c.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_RealObjInInfinityXJsz
import Definitions.hex_88.hex_a9.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfGapHyp
import Definitions.hex_d6.hex_41.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DoubleCosetBesselBoundOfGapConstantLe
import Definitions.hex_27.hex_90.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_StepThmBPinnedCOfN
import Definitions.hex_cb.hex_82.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ThmBFinal
import Definitions.hex_e3.hex_13.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_Closed
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.Pf
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest

theorem Formalism.MainStatements.RowRest.uniform_restriction_bound : ThmBChain6.AmplitudeBoundsAllChoicesUniform := by sorry
