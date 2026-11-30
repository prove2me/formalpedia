-- Prove2me | Theorems.hex_0b.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_pairVal_bound_0f28aa58c5b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_pairVal_bound_0f28aa58c5b6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:22.28225+00:00
-- url     : https://prove2.me/theorems/0b1c6404-e18e-561b-b9fb-d2ac423c98f5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure pair Val bound 0f28aa58c5b6: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure pair Val bound 0f28aa58c5b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure pair Val bound 0f28aa58c5b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure pair Val bound 0f28aa58c5b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L41-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L41-L78

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_pairVal_bound_0f28aa58c5b6 {m : ConeMetric ℂ (Ix κ)} (hm : IsSmoothMetric m) {n : ℕ} {b b' : MvPolynomial (Ix κ) ℚ}
    (hb : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b = map (Int.castRingHom ℚ) f)
    (hb' : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b' = map (Int.castRingHom ℚ) f) :
    Measurable (pairVal m n b b') ∧ ∃ C : ℝ, ∀ z, ‖pairVal m n b b' z‖ ≤ C := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSymMeasure».«pairVal_bound» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_pairVal_bound_0f28aa58c5b6
