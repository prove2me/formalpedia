-- Prove2me | Theorems.hex_14.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_mem_range_map_iff_368d3f4cf23c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_mem_range_map_iff_368d3f4cf23c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:20.136127+00:00
-- url     : https://prove2.me/theorems/14793a4b-8afd-5f3f-ac1b-fd2fff6b9f47
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral mem range map iff 368d3f4cf23c: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral mem range map iff 368d3f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral mem range map iff 368d3f4cf23c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral mem range map iff 368d3f4cf23c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L26-L37

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_mem_range_map_iff_368d3f4cf23c {τ : Type*} (V : Subring ℚ) (F : MvPolynomial τ ℚ) :
    F ∈ (map V.subtype).range ↔ ∀ ν, F.coeff ν ∈ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomNormPIntegral».«mem_range_map_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_mem_range_map_iff_368d3f4cf23c
