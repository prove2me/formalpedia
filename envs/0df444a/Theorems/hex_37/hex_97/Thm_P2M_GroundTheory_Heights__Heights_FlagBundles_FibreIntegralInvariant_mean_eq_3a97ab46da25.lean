-- Prove2me | Theorems.hex_37.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_mean_eq_3a97ab46da25
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_mean_eq_3a97ab46da25
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:34:22.135079+00:00
-- url     : https://prove2.me/theorems/3797ed9f-87a0-4b86-b61a-6a7505bbc7ac
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant mean eq 3a97ab46da25: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant mean eq 3a97ab46da25
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant mean eq 3a97ab46da25 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant mean eq 3a97ab46da25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L130-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L130-L154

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_mean_eq_3a97ab46da25 (k : ℕ) (a : E3) :
    ∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ *
        eval ![⟪a, (p.1 : E3)⟫_ℝ, ⟪a, (p.2 : E3)⟫_ℝ] (gMixed k) ∂pairMeasure =
      fibreConstant k * ⟪a, a⟫_ℝ ^ (k - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«mean_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_mean_eq_3a97ab46da25
