-- Prove2me | Theorems.hex_41.hex_82.Thm_ReciprocityTheory_L2DbarEstimates_regMAll
-- name    : ReciprocityTheory.L2DbarEstimates.regMAll
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:11:56.777046+00:00
-- url     : https://prove2.me/theorems/41823982-73f4-52ba-bdb8-aaa060a99367
-- title:
--   L2 Dbar Estimates: reg MAll
-- statement:
--   The L2 Dbar Estimates construction uses the reg MAll property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/NormFibrations/Hormander.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/NormFibrations/Hormander.lean#L20-L22

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_18.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Imports
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Definitions.hex_9f.hex_47.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_Imports
import Definitions.hex_bb.hex_7a.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Imports
import Definitions.hex_a8.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegBall
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_1f.hex_8a.Def_ReciprocityTheory_L2DbarEstimates_BasicIdentity_ImportsAlt
import Definitions.hex_c7.hex_91.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_HStatementOf
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
import Definitions.hex_b7.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_Imports
import Definitions.hex_fb.hex_25.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Imports
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory

theorem ReciprocityTheory.L2DbarEstimates.regMAll (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : F.RegMStatement n M := by sorry
