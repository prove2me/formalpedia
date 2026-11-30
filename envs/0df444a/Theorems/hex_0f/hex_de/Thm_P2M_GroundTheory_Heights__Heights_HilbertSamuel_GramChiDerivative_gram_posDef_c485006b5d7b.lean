-- Prove2me | Theorems.hex_0f.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:36:51.994483+00:00
-- url     : https://prove2.me/theorems/0fde080a-bd1f-4e45-9607-2877f5ca6ded
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative gram pos Def c485006b5d7b: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative gram pos Def c485006b5d7b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative gram pos Def c485006b5d7b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative gram pos Def c485006b5d7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L108-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L108-L142

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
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
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b (W : Weight L) (dV : SmoothVolume A) {n : ℕ}
    {V : Submodule ℂ (Fin A.n → X → ℂ)} (hV : V ≤ L.sections n) {m : ℕ}
    (e : Module.Basis (Fin m) ℂ V) :
    (gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ))).PosDef := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«gram_posDef» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_gram_posDef_c485006b5d7b
