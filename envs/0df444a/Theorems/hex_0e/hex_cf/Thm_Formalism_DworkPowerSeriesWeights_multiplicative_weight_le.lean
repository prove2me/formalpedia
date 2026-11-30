-- Prove2me | Theorems.hex_0e.hex_cf.Thm_Formalism_DworkPowerSeriesWeights_multiplicative_weight_le
-- name    : Formalism.DworkPowerSeriesWeights.multiplicative_weight_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T20:45:31.815844+00:00
-- url     : https://prove2.me/theorems/0ecf2a39-2475-46b9-b182-e56dbeee1d18
-- title:
--   Dwork Power Series Weights: multiplicative weight le
-- statement:
--   The Dwork Power Series Weights construction uses the multiplicative weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/NormNatCastEqPowPadicValNat.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/NormNatCastEqPowPadicValNat.lean#L32-L47

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_4a.hex_ad.Def_Formalism_IncomingBounds_FlowDegreeBounds_ProdRangeEqFactorialMulProdIco
import Definitions.hex_83.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormNatCastEqOneOfNotDvd
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v
open Formalism Formalism.DworkPowerSeriesWeights

theorem Formalism.DworkPowerSeriesWeights.multiplicative_weight_le : MulWtLe.{u, v} := by sorry
