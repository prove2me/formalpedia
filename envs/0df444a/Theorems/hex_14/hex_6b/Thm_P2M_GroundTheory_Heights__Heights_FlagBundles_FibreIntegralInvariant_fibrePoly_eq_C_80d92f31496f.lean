-- Prove2me | Theorems.hex_14.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_C_80d92f31496f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_C_80d92f31496f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:50:54.274208+00:00
-- url     : https://prove2.me/theorems/146be711-cc93-5b77-868a-645009ff4f51
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq C 80d92f31496f: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq C 80d92f
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq C 80d92f31496f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant fibre Poly eq C 80d92f31496f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L217-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L217-L238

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_C_80d92f31496f (h0 : FibreConstantClosedForm.Statement) (k : ℕ) :
    fibrePoly k = C (fibreConstant k) * (∑ i, X i ^ 2) ^ (k - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«fibrePoly_eq_C» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_fibrePoly_eq_C_80d92f31496f
