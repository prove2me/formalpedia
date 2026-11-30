-- Prove2me | Theorems.hex_2f.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_sup_le_gram_c67c204dd249
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_sup_le_gram_c67c204dd249
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:52.7648+00:00
-- url     : https://prove2.me/theorems/2f0a4a15-eb26-559c-869e-be5750af7f9f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sup le gram c67c204dd249: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sup le gram c67c204dd249
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sup le gram c67c204dd249 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym sup le gram c67c204dd249 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L192-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L192-L245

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_sup_le_gram_c67c204dd249 (hR : ResolutionSupBound.Statement) (d : HSMDatum D Ω κ) :
    ∃ K : ℝ, ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), 1 ≤ n → IsSecBasis d.x n b →
      ∀ (c : Fin r → ℂ), ∀ z ∈ pts (coordIdeal ℤ d.x),
        ‖∑ k, c k * secFun (b k) z‖ ^ 2 * wgt d.m n z ≤
          K * (n : ℝ) ^ D * bNormSq (symMeasure d) (fun k => secFun (b k)) (wgt d.m n) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«sup_le_gram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_sup_le_gram_c67c204dd249
