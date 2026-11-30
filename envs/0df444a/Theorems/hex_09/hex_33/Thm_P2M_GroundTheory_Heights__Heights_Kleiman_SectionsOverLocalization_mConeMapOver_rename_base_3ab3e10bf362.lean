-- Prove2me | Theorems.hex_09.hex_33.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_rename_base_3ab3e10bf362
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_rename_base_3ab3e10bf362
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:44.951609+00:00
-- url     : https://prove2.me/theorems/093313e4-466f-51eb-bd14-062700ef6545
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over rename base 3ab3e10bf362: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over rename base 3ab3e10bf362 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over rename base 3ab3e10bf362 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L44-L52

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_rename_base_3ab3e10bf362 {k : Type} [Field k] {N : ℕ} {Ω : Type} [Field Ω] [Algebra k Ω]
    (x : Fin (N + 1) → Ω) {m : ℕ} (s : Fin m → Ω) {F : Kleiman.Poly k N} {D : ℕ} (hF : F.IsHomogeneous D) :
    mConeMapOver k (graphVec x s) (rename (fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ c, graphIdx N m c)) F) =
      C (aeval x F) * X baseBlock ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mConeMapOver_rename_base» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_rename_base_3ab3e10bf362
