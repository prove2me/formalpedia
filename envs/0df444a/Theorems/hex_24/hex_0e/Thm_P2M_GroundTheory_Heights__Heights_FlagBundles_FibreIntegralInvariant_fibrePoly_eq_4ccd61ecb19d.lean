-- Prove2me | Theorems.hex_24.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_4ccd61ecb19d
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_4ccd61ecb19d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:26.541786+00:00
-- url     : https://prove2.me/theorems/240e7d89-cac3-52d4-b4a7-e9ecb5127043
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq 4ccd61ecb19d: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq 4ccd61ecb1
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq 4ccd61ecb19d construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq 4ccd61ecb19d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L166-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L166-L168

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_4ccd61ecb19d (k : ℕ) : fibrePoly k = ∑ μ ∈ (fibreQ k).support,
    monomial μ (∫ p, kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ * coeff μ (fibreQ k) p ∂pairMeasure) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«fibrePoly_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_4ccd61ecb19d
