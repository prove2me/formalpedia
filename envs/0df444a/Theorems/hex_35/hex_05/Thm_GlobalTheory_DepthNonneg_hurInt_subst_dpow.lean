-- Prove2me | Theorems.hex_35.hex_05.Thm_GlobalTheory_DepthNonneg_hurInt_subst_dpow
-- name    : GlobalTheory.DepthNonneg.hurInt_subst_dpow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:13:31.317803+00:00
-- url     : https://prove2.me/theorems/3505ebef-d9f6-58cb-bcc0-91732b7dc45b
-- title:
--   Depth Nonneg: hur Int subst dpow
-- statement:
--   The Depth Nonneg construction uses the hur Int subst dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L264-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean#L264-L280

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable [CharZero C]

theorem GlobalTheory.DepthNonneg.hurInt_subst_dpow {σ τ : Type} [Fintype τ] {ℓ : σ → MvPowerSeries τ C} (hS : HasSubst ℓ)
    (hℓ : ∀ s n, HurInt v (dpow n (ℓ s))) {h : MvPowerSeries σ C} (hh : HurInt v h) :
    HurInt v (subst ℓ h) := by sorry
