-- Prove2me | Theorems.hex_48.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_genPtOf_9908cd24dcd5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_genPtOf_9908cd24dcd5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:21.784009+00:00
-- url     : https://prove2.me/theorems/484403b3-d442-56c1-a121-3c6af483dcbc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval gen Pt Of 9908cd24dcd5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval gen Pt Of 9908cd24dcd5
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval gen Pt Of 9908cd24dcd5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval gen Pt Of 9908cd24dcd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean#L33-L41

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
omit [Fintype K] [DecidableEq K] [∀ a, Fintype (ι a)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_genPtOf_9908cd24dcd5 (W : Ideal (NumbersDVR.MRing ι k)) [W.IsPrime] (g : NumbersDVR.MRing ι k) :
    aeval (genPtOf W) g = algebraMap _ (FractionRing (NumbersDVR.MRing ι k ⧸ W)) (Ideal.Quotient.mk W g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_genPtOf» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_genPtOf_9908cd24dcd5
