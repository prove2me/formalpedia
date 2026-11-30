-- Prove2me | Theorems.hex_3e.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_secOver_mul_d441e882b456
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_secOver_mul_d441e882b456
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:15.969283+00:00
-- url     : https://prove2.me/theorems/3ea6dbaa-e764-5764-8baa-21d8bc3af424
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated sec Over mul d441e882b456: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated sec Over mul d441e882b456 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Model Twist Generated sec Over mul d441e882b456 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSubEqChartSecOver.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistSubEqChartSecOver.lean#L18-L30

import Mathlib
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_d5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSubEqChartSecOver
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ModelTwistGenerated
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_secOver_mul_d441e882b456 (y : (Σ k, ι k) → Ω) {β γ : K → ℤ} {a b : Ω} (ha : a ∈ secOver S y β)
    (hb : b ∈ secOver S y γ) : a * b ∈ secOver S y (β + γ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ModelTwistGenerated».«secOver_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistGenerated_secOver_mul_d441e882b456
