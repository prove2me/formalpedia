-- Prove2me | Theorems.hex_34.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vM
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:49:26.410078+00:00
-- url     : https://prove2.me/theorems/344cf809-9974-5a34-b585-3b44985d126d
-- title:
--   Lem K: k2v M
-- statement:
--   The Lem K construction uses the k2v M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IndicatorRholMem.lean#L157-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/IndicatorRholMem.lean#L157-L202

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_40.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vM (lam : Fin n → ℝ) (μ : Fin n → ℤ) (hμ : IsMu lam μ) :
    IsGlRep (eMM μ) ∧ (∀ a b, b < a → eMM μ a b (phiMM μ) = 0) ∧
      (∀ a, eMM μ a a (phiMM μ) = ((lam a + rho n a : ℝ) : ℂ) • phiMM μ) ∧
      genSub (eMM μ) (Submodule.span ℂ {phiMM μ}) = ⊤ := by sorry
