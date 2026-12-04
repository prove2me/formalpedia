-- Prove2me | Theorems.hex_36.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_Loss7_term_le
-- name    : Formalism.L2.GlobalTheoryTheory.Loss7.term_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:23:12.546612+00:00
-- url     : https://prove2.me/theorems/36a0a9d6-5e01-565f-82f3-d697c526ce67
-- title:
--   Loss7: term le
-- statement:
--   The Loss7 construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L238-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LossRequirementsOfSmallShares.lean#L238-L247

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Theorems.hex_af.hex_f6.Thm_Formalism_G0_ChoiceOfTopsP_term_le
import Theorems.hex_4a.hex_2c.Thm_Formalism_G0_TailConcavityP_term_le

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

theorem Formalism.L2.GlobalTheoryTheory.Loss7.term_le (θ s : ℝ) (hθ : 0 < θ) (hs : 0 ≤ s) : ((if θ < s then 2 else 0) + 4 * s : ℝ) ≤ (2 / θ + 4) * s := by sorry
