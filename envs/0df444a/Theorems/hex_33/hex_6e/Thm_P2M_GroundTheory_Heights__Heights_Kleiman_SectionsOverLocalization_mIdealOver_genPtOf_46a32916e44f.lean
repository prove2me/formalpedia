-- Prove2me | Theorems.hex_33.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_genPtOf_46a32916e44f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_genPtOf_46a32916e44f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:10.363345+00:00
-- url     : https://prove2.me/theorems/336e0f00-9fe6-5b39-9253-4fefed202537
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over gen Pt Of 46a32916e44f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over gen Pt O
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over gen Pt Of 46a32916e44f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Ideal Over gen Pt Of 46a32916e44f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L43-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L43-L60

import Mathlib
import Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
import Definitions.hex_69.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTail
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ a, Fintype (ι a)] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_genPtOf_46a32916e44f (W : Ideal (NumbersDVR.MRing ι k)) [W.IsPrime] (hh : NumbersDVR.IsMultiHomogIdeal W) :
    mIdealOver k (genPtOf W) = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mIdealOver_genPtOf» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mIdealOver_genPtOf_46a32916e44f
