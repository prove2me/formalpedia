-- Prove2me | Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:02:07.823512+00:00
-- url     : https://prove2.me/theorems/1027b4dd-6422-5409-b907-662507f194ce
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel hpow a apply 415bf80f6314: P2 M Ground Theory Heights  Heights Hilbert Samuel hpow a apply 415bf80f6314
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel hpow a apply 415bf80f6314 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel hpow a apply 415bf80f6314 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L34-L36

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314 (A : HermLine ι) (τ : ℕ) (k : K) :
    (IndefiniteRowSideFullHecke.HilbertSamuel.hpow A τ).a k = τ * A.a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«hpow_a_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_hpow_a_apply_415bf80f6314
