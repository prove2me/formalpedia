-- Prove2me | Theorems.hex_02.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_minpoly_coeff_zero_ne_41413cd8ce5b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_minpoly_coeff_zero_ne_41413cd8ce5b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:24:49.368132+00:00
-- url     : https://prove2.me/theorems/022728ed-5fbc-5ba1-928f-d32b0a8a81b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form minpoly coeff zero ne 41413cd8ce5b: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form minpoly coeff zero ne 41
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form minpoly coeff zero ne 41413cd8ce5b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Avoiding Form minpoly coeff zero ne 41413cd8ce5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L218-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsHomogeneousComponentNeZero.lean#L218-L236

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_minpoly_coeff_zero_ne_41413cd8ce5b {S : Subalgebra ℚ (Polynomial Ω)} {α : Polynomial Ω} (hα : IsIntegral S α)
    (h0 : α ≠ 0) : (minpoly S α).coeff 0 ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjAvoidingForm».«minpoly_coeff_zero_ne» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_minpoly_coeff_zero_ne_41413cd8ce5b
