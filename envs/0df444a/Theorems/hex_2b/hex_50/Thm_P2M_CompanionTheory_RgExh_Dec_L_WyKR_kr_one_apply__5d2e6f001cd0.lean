-- Prove2me | Theorems.hex_2b.hex_50.Thm_P2M_CompanionTheory_RgExh_Dec_L_WyKR_kr_one_apply__5d2e6f001cd0
-- name    : P2M_CompanionTheory_RgExh_Dec_L_WyKR_kr_one_apply__5d2e6f001cd0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:14.431145+00:00
-- url     : https://prove2.me/theorems/2b50d8c9-4625-5a9c-868d-aac818dd8021
-- title:
--   P2 M Companion Theory Rg Exh Dec L Wy KR kr one apply  5d2e6f001cd0: P2 M Companion Theory Rg Exh Dec L Wy KR kr one apply  5d2e6f001cd0
-- statement:
--   The P2 M Companion Theory Rg Exh Dec L Wy KR kr one apply  5d2e6f001cd0 construction uses the P2 M Companion Theory Rg Exh Dec L Wy KR kr one apply  5d2e6f001cd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/RightKTypes/CommuteOmTensRho.lean#L45-L48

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

theorem P2M_CompanionTheory_RgExh_Dec_L_WyKR_kr_one_apply__5d2e6f001cd0 (k : S7.KG ε) (b d : Fin n) :
    ∑ i, (S7.toMK k)ᴴ b i * S7.toMK k i d = if b = d then 1 else 0 := by sorry

alias «CompanionTheory».«RgExh».«Dec».«L».«WyKR».«kr_one_apply'» := P2M_CompanionTheory_RgExh_Dec_L_WyKR_kr_one_apply__5d2e6f001cd0
