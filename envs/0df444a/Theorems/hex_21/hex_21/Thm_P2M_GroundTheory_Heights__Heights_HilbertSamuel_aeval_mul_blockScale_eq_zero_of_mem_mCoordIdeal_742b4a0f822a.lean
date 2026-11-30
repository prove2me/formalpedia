-- Prove2me | Theorems.hex_21.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_eq_zero_of_mem_mCoordIdeal_742b4a0f822a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_eq_zero_of_mem_mCoordIdeal_742b4a0f822a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:44:52.397569+00:00
-- url     : https://prove2.me/theorems/212135c4-cb64-5dda-a587-e38eaa9c3dcb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale eq zero of mem m Coord Ideal 742b4a0f822a: P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale eq zero of
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale eq zero of mem m Coord Ideal 742b4a0f822a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel aeval mul block Scale eq zero of mem m Coord Ideal 742b4a0f822a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartPrimePowerInverse.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartPrimePowerInverse.lean#L26-L32

import Mathlib
import Definitions.hex_79.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartPrimePowerInverse
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeNull
import Definitions.hex_eb.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartPrimePowerInverse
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_eq_zero_of_mem_mCoordIdeal_742b4a0f822a {K : Type*} [Fintype K] {ι : K → Type*}
    [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω] {y : (Σ k, ι k) → Ω} {f : MRing ι}
    (hf : f ∈ mCoordIdeal y) (t : K → Ω) : aeval (fun p => y p * t p.1) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«aeval_mul_blockScale_eq_zero_of_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_aeval_mul_blockScale_eq_zero_of_mem_mCoordIdeal_742b4a0f822a
