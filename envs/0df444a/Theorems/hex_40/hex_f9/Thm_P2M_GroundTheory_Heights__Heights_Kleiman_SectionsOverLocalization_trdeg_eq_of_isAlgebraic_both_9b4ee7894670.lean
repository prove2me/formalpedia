-- Prove2me | Theorems.hex_40.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_eq_of_isAlgebraic_both_9b4ee7894670
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_eq_of_isAlgebraic_both_9b4ee7894670
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:57.459282+00:00
-- url     : https://prove2.me/theorems/40f98e7f-333e-5047-802b-2ded6f5c8c7d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg eq of is Algebraic both 9b4ee7894670: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg eq of is
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg eq of is Algebraic both 9b4ee7894670 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization trdeg eq of is Algebraic both 9b4ee7894670 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TrdegEqOfLeOfIsAlgebraic.lean#L40-L50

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
variable {F : Type} [Field F] {B : Type} [CommRing B] [IsDomain B] [Algebra F B]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_eq_of_isAlgebraic_both_9b4ee7894670 {S T : Subalgebra F B} (h₁ : ∀ t ∈ T, IsAlgebraic S t)
    (h₂ : ∀ s ∈ S, IsAlgebraic T s) : Algebra.trdeg F S = Algebra.trdeg F T := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«trdeg_eq_of_isAlgebraic_both» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_trdeg_eq_of_isAlgebraic_both_9b4ee7894670
