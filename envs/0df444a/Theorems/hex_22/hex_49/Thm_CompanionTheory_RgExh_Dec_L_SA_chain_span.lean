-- Prove2me | Theorems.hex_22.hex_49.Thm_CompanionTheory_RgExh_Dec_L_SA_chain_span
-- name    : CompanionTheory.RgExh.Dec.L.SA.chain_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:40.297152+00:00
-- url     : https://prove2.me/theorems/2249d22d-41e8-5eeb-86b1-40946f54e48d
-- title:
--   SA: chain span
-- statement:
--   The SA construction uses the chain span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L153-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/DecayAssembly/EnormAddSqLe.lean#L153-L204

import Definitions.hex_00.hex_8d.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_Imports
import Definitions.hex_d5.hex_89.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_DecayAssembly_EnormAddSqLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L CompanionTheory.RgExh.Dec.L.SA
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.RgExh.Dec.L.SA.chain_span {n : ℕ} {ι : Type*} (G : ι → (Matrix (Fin n) (Fin n) ℂ → ℂ)) (ε : Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : S7.UJ ε → ℝ) (m : ℕ) (z : Fin m → ℂ)
    (hG : ∀ p, ChainQ ε (Submodule.span ℂ (Set.range G)) A τ m z (G p)) :
    ∀ f ∈ Submodule.span ℂ (Set.range G), ChainQ ε (Submodule.span ℂ (Set.range G)) A τ m z f := by sorry
