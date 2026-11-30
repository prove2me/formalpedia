-- Prove2me | Theorems.hex_0c.hex_75.Thm_CompanionTheory_RgExh_Dec_L_WyKR_stepRho_compat
-- name    : CompanionTheory.RgExh.Dec.L.WyKR.stepRho_compat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:14.057006+00:00
-- url     : https://prove2.me/theorems/0c753266-019a-5654-a6ea-df4b12b71203
-- title:
--   Wy KR: step Rho compat
-- statement:
--   The Wy KR construction uses the step Rho compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L145-L150

import Definitions.hex_ae.hex_39.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CoefFam
import Definitions.hex_35.hex_27.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_RightKTypes_CommuteOmTensRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.WyKR
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {X : GMod n}

theorem CompanionTheory.RgExh.Dec.L.WyKR.stepRho_compat (A : KAct ε X) (z : ℂ) (k : S7.KG ε) (a b : Fin n) (x : (step X z).V) :
    stepRho A z k ((step X z).E a b x) =
      ∑ c, ∑ d, (S7.toMK k c a * (S7.toMK k)ᴴ b d) • (step X z).E c d (stepRho A z k x) := by sorry
