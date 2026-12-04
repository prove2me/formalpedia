-- Prove2me | Theorems.hex_1c.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_loss_requirements_of_local_input
-- name    : Formalism.L2.GlobalTheoryTheory.Loss7.loss_requirements_of_local_input
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:06:25.257092+00:00
-- url     : https://prove2.me/theorems/1c87b24e-2451-5c92-b79e-4da8ba43a9c4
-- title:
--   Loss7: loss requirements of local input
-- statement:
--   The Loss7 construction uses the loss requirements of local input property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L331-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L331-L335

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.L2.GlobalTheoryTheory.Loss7.loss_requirements_of_local_input (C0 CH : ℝ) (h : ChosenE Fm C0 CH) (hG : LinkG Fm) (hc : Fm.CoverAll) :
    WeightVectorSmallSharesSeven Fm C0 CH := by sorry
