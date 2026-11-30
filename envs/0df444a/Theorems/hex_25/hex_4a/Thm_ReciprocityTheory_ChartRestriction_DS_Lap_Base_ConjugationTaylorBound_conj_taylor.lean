-- Prove2me | Theorems.hex_25.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_ConjugationTaylorBound_conj_taylor
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.conj_taylor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:32:01.951194+00:00
-- url     : https://prove2.me/theorems/254aed16-4754-5ec2-a358-87d69774e4f5
-- title:
--   Conjugation Taylor Bound: conj taylor
-- statement:
--   The Conjugation Taylor Bound construction uses the conj taylor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L56-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L56-L121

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.ConjugationTaylorBound.conj_taylor (Y M : 𝔸) (τ r m : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hY : ‖Y‖ ≤ r)
    (hM : ‖M‖ ≤ m) :
    ‖NormedSpace.exp ((τ : ℂ) • Y) * M * NormedSpace.exp (-((τ : ℂ) • Y)) - M -
        (τ : ℂ) • (Y * M - M * Y)‖ ≤
      m * (2 * r ^ 2 * Real.exp r + r ^ 2 + 2 * r ^ 3 * Real.exp r + r ^ 4 * Real.exp r ^ 2) *
        τ ^ 2 := by sorry
