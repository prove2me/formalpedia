-- Prove2me | Theorems.hex_0a.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurableEmbedding_pair_c8dcc8f74ca4
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurableEmbedding_pair_c8dcc8f74ca4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:39.513972+00:00
-- url     : https://prove2.me/theorems/0aec00f5-6774-432e-aad3-770466531921
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measurable Embedding pair c8dcc8f74ca4: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measurable E
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measurable Embedding pair c8dcc8f74ca4 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant measurable Embedding pair c8dcc8f74ca4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L115-L117

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreIntegralInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory
open scoped InnerProductSpace Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreIntegralInvariant

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurableEmbedding_pair_c8dcc8f74ca4 (R : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurableEmbedding (Prod.map (sphereMap R) (sphereMap R)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«measurableEmbedding_pair» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_measurableEmbedding_pair_c8dcc8f74ca4
