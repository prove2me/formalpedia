-- Prove2me | Theorems.hex_01.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_X__0829448b0d4d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_X__0829448b0d4d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:49.869854+00:00
-- url     : https://prove2.me/theorems/013dfc21-19ff-5279-98ad-d911fdabe8e4
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over X  0829448b0d4d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over X  082944
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over X  0829448b0d4d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over X  0829448b0d4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L54-L57

import Mathlib
import Definitions.hex_0e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XNotMemMIdealOver
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_0d.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormDivOfMemChartRing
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_X__0829448b0d4d {k : Type} [Field k] {N : ℕ} {Ω : Type} [Field Ω] [Algebra k Ω] {m : ℕ}
    (y : (Σ c, graphIdx N m c) → Ω) (v : Σ c, graphIdx N m c) :
    mConeMapOver k y (X v) = C (y v) * X v.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mConeMapOver_X'» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_X__0829448b0d4d
