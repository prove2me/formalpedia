-- Prove2me | Theorems.hex_17.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:35:45.305856+00:00
-- url     : https://prove2.me/theorems/178ebcf3-0998-4a37-84d9-87877d9eb777
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative integral pt Inner sum 07cd54474ed1: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative integral pt Inner sum
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative integral pt Inner sum 07cd54474ed1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative integral pt Inner sum 07cd54474ed1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L88-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L88-L106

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1 (W : Weight L) (dV : SmoothVolume A) {n : ℕ} {ι : Type*} [Fintype ι]
    (f : X → ℂ) (hf : Continuous f) (α β : ι → ℂ) (s : ι → Fin A.n → X → ℂ)
    (hs : ∀ c, s c ∈ L.sections n) :
    ∫ x, f x * ptInner W n (∑ c, α c • s c) (∑ d, β d • s d) x ∂dV.μ =
      ∑ c, ∑ d, α c * conj (β d) * ∫ x, f x * ptInner W n (s c) (s d) x ∂dV.μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«integral_ptInner_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_integral_ptInner_sum_07cd54474ed1
