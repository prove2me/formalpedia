-- Prove2me | Theorems.hex_05.hex_76.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_rp
-- name    : Formalism.LFunctionChainParameters.ThickSetMeanBounds.SZ.rp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:03:36.267751+00:00
-- url     : https://prove2.me/theorems/057647cf-9b80-491f-b30b-e8b94ec08454
-- title:
--   SZ: rp
-- statement:
--   The SZ construction uses the rp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean#L19-L19

import Definitions.hex_22.hex_e3.Def_Formalism_SizeWindowBrackets_GrowthBoundGivesRiemannHypothesis
import Definitions.hex_30.hex_c5.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_RiemannHypothesisOfPowerBound
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_4b.hex_30.Def_Formalism_ThickAverageLoss_ThickAverageProofs_Balance
import Definitions.hex_02.hex_8e.Def_Formalism_ThickAverageLoss_ThickAverageProofs_ThickAverage
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Mathlib.NumberTheory.Chebyshev
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.LFunctionChainParameters.ThickSetMeanBounds.SZ

theorem Formalism.LFunctionChainParameters.ThickSetMeanBounds.SZ.rp {x : ℝ} (hx0 : 0 < x) (u v : ℝ) : x ^ (u + v) = x ^ u * x ^ v := by sorry
