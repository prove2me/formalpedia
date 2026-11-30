-- Prove2me | Theorems.hex_3a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_smul_of_isHomogeneous_2765ce63907e
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_smul_of_isHomogeneous_2765ce63907e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:24.497732+00:00
-- url     : https://prove2.me/theorems/3ae27d6a-1b5a-432a-a66a-ac10b69e26b9
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval smul of is Homogeneous 2765ce63907e: P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval smul
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval smul of is Homogeneous 2765ce63907e construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Fibre Integral Invariant eval smul of is Homogeneous 2765ce63907e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PFibreIntegralInvariant.lean#L14-L26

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_smul_of_isHomogeneous_2765ce63907e {σ : Type*} {φ : MvPolynomial σ ℝ} {n : ℕ}
    (h : φ.IsHomogeneous n) (s : ℝ) (x : σ → ℝ) : eval (s • x) φ = s ^ n * eval x φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«FibreIntegralInvariant».«eval_smul_of_isHomogeneous» := P2M_GroundTheory_Heights__Heights_FlagBundles_FibreIntegralInvariant_eval_smul_of_isHomogeneous_2765ce63907e
