-- Prove2me | Theorems.hex_3e.hex_64.Thm_GlobalTheory_QuadFibre_IsSqrtOn_div_mem_of_mem_smul
-- name    : GlobalTheory.QuadFibre.IsSqrtOn.div_mem_of_mem_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T19:05:39.920804+00:00
-- url     : https://prove2.me/theorems/3e6497f2-373a-446b-bacd-e90351a2d73f
-- title:
--   Is Sqrt On: div mem of mem smul
-- statement:
--   The Is Sqrt On construction uses the div mem of mem smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegrableContinuousOnAveragedFibreIntegral.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IntegrableContinuousOnAveragedFibreIntegral.lean#L9-L24

import Mathlib
import Definitions.hex_8d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibOfZero
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegrableContinuousOnAveragedFibreIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped Pointwise
open GlobalTheory GlobalTheory.QuadFibre

theorem GlobalTheory.QuadFibre.IsSqrtOn.div_mem_of_mem_smul {K : Type} [NormedField K] {U : Set K} {s : K → K}
    (h : IsSqrtOn U s) {t₀ t y : K} (h0 : t₀ ≠ 0) (ht : t ∈ t₀ • U) (hy : y ∈ t₀ • U) :
    y ≠ 0 ∧ t / y ∈ U := by sorry
