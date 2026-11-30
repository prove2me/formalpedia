-- Prove2me | Theorems.hex_28.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_trdeg_chartRing_eq_f65fd691e273
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_trdeg_chartRing_eq_f65fd691e273
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:42.74533+00:00
-- url     : https://prove2.me/theorems/2885cf08-6df6-598c-9116-f0f3711bc960
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists trdeg chart Ring eq f65fd691e273: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists trdeg char
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists trdeg chart Ring eq f65fd691e273 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists trdeg chart Ring eq f65fd691e273 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L81-L97

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_trdeg_chartRing_eq_f65fd691e273 {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω) (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel F y y') (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ c' : ∀ k, ι' k, (∀ k, y' ⟨k, c' k⟩ ≠ 0) ∧
      Algebra.trdeg F (chartRingOver F y c) = Algebra.trdeg F (chartRingOver F y' c') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_trdeg_chartRing_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_trdeg_chartRing_eq_f65fd691e273
