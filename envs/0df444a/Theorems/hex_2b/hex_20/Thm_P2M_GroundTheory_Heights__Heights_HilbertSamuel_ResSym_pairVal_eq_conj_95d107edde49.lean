-- Prove2me | Theorems.hex_2b.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:58.664521+00:00
-- url     : https://prove2.me/theorems/2b207a05-ee43-5e4b-8525-5a50ac898af0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pair Val eq conj 95d107edde49: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pair Val eq conj 95d107edde49
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pair Val eq conj 95d107edde49 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym pair Val eq conj 95d107edde49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L247-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L247-L251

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49 (m : ConeMetric ℂ (Ix κ)) (n : ℕ) (b b' : MvPolynomial (Ix κ) ℚ) (z : Ix κ → ℂ) :
    pairVal m n b b' z = starRingEnd ℂ (starRingEnd ℂ (secFun b z) * secFun b' z * (wgt m n z : ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«pairVal_eq_conj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49
