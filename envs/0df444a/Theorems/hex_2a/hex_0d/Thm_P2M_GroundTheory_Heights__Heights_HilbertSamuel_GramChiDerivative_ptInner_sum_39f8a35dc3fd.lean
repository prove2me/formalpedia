-- Prove2me | Theorems.hex_2a.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_sum_39f8a35dc3fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_sum_39f8a35dc3fd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:11.493484+00:00
-- url     : https://prove2.me/theorems/2a0d4a36-fc9d-5ca3-a25d-14c517460e90
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner sum 39f8a35dc3fd: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner sum 39f8a35dc3fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner sum 39f8a35dc3fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner sum 39f8a35dc3fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L19-L27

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_sum_39f8a35dc3fd {ι : Type*} [Fintype ι] (W : Weight L) (n : ℕ) (α β : ι → ℂ)
    (s : ι → Fin A.n → X → ℂ) (x : X) :
    ptInner W n (∑ c, α c • s c) (∑ d, β d • s d) x =
      ∑ c, ∑ d, α c * conj (β d) * ptInner W n (s c) (s d) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«ptInner_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_sum_39f8a35dc3fd
