-- Prove2me | Theorems.hex_46.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:42:22.134056+00:00
-- url     : https://prove2.me/theorems/46ee1ab9-ee73-44dc-8866-f81a260922e6
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable kernel e639ffba81da: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable kernel e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable kernel e639ffba81da construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant integrable kernel e639ffba81da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L190-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L190-L201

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da (h0 : FibreConstantClosedForm.Statement) :
    Integrable (fun p : Sphere2 × Sphere2 => kernelL ⟪(p.1 : E3), (p.2 : E3)⟫_ℝ) pairMeasure := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«integrable_kernel» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_integrable_kernel_e639ffba81da
