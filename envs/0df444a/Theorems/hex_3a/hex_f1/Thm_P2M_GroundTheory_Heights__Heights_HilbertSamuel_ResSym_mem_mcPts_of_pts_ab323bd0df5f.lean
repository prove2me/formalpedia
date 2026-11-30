-- Prove2me | Theorems.hex_3a.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_mem_mcPts_of_pts_ab323bd0df5f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_mem_mcPts_of_pts_ab323bd0df5f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:22.312786+00:00
-- url     : https://prove2.me/theorems/3af11369-78c4-5a97-a0fd-56f46addabdf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym mem mc Pts of pts ab323bd0df5f: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym mem mc Pts of pts ab323bd0df5f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym mem mc Pts of pts ab323bd0df5f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym mem mc Pts of pts ab323bd0df5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L73-L77

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_mem_mcPts_of_pts_ab323bd0df5f {x : Ix κ → Ω} {z : Ix κ → ℂ} (hz : z ∈ pts (coordIdeal ℤ x)) :
    z ∈ mcPts (ι := GlobalTheory κ) (coordIdeal ℤ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«mem_mcPts_of_pts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_mem_mcPts_of_pts_ab323bd0df5f
