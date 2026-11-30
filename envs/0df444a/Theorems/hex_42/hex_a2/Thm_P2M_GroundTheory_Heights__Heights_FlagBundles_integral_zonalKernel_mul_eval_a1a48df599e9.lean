-- Prove2me | Theorems.hex_42.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_zonalKernel_mul_eval_a1a48df599e9
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_integral_zonalKernel_mul_eval_a1a48df599e9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:37.793923+00:00
-- url     : https://prove2.me/theorems/42a2a892-68c1-4ec6-975a-82af0978b525
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles integral zonal Kernel mul eval a1a48df599e9: P2 M Ground Theory Heights  Heights Flag Bundles integral zonal Kernel mul eval a1a48df599e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles integral zonal Kernel mul eval a1a48df599e9 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles integral zonal Kernel mul eval a1a48df599e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L99-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L99-L178

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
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
open Polynomial MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_integral_zonalKernel_mul_eval_a1a48df599e9 (H w ρ σ : ℝ[X]) (e : ℝ)
    (hw : derivative ((X ^ 2 - C 1) * w) = H - C e)
    (hρ : derivative ρ = -((X + C 1) * w)) (hσ : derivative σ = (C 1 - X) * w)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∫ y in (-1 : ℝ)..1, zonalKernel x y * H.eval y =
      -e + (1 / 2) * (ρ.eval x - ρ.eval (-1) - σ.eval x + σ.eval 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«integral_zonalKernel_mul_eval» := P2M_GroundTheory_Heights__Heights_FlagBundles_integral_zonalKernel_mul_eval_a1a48df599e9
