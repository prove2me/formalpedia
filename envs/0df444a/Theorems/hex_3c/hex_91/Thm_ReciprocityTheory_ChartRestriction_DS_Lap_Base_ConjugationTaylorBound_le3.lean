-- Prove2me | Theorems.hex_3c.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_ConjugationTaylorBound_le3
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.le3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:32:02.453732+00:00
-- url     : https://prove2.me/theorems/3c91d06e-6168-527d-90d4-9959c5da339c
-- title:
--   Conjugation Taylor Bound: le3
-- statement:
--   The Conjugation Taylor Bound construction uses the le3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L52-L54

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound
open scoped Nat
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.le3 {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ A) (h2 : b ≤ B)
    (h3 : c ≤ C) : a * b * c ≤ A * B * C := by sorry
