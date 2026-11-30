-- Prove2me | Theorems.hex_1d.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_coord_mem_c2975cdd71d8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_coord_mem_c2975cdd71d8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:22.854478+00:00
-- url     : https://prove2.me/theorems/1daecf82-0cb0-566f-acdf-6db7df15b125
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly coord mem c2975cdd71d8: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly coord mem c2975cdd71d8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly coord mem c2975cdd71d8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly coord mem c2975cdd71d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L25-L33

import Mathlib
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_94.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelChartPoly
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelChartPoly
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_coord_mem_c2975cdd71d8 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Σ k, ι k) [DecidableEq K] :
    y p ∈ relSecM R y (Pi.single p.1 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelChartPoly».«coord_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_coord_mem_c2975cdd71d8
