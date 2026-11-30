-- Prove2me | Theorems.hex_1b.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistMul_twist_twistSys_524735d2a69b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistMul_twist_twistSys_524735d2a69b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:42.662131+00:00
-- url     : https://prove2.me/theorems/1bb4bdb9-5832-5b85-b02a-a5eb1eaed3d3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Mul twist twist Sys 524735d2a69b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Mul twist tw
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Mul twist twist Sys 524735d2a69b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Mul twist twist Sys 524735d2a69b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistMulTwistTwistSys.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/TwistMulTwistTwistSys.lean#L16-L19

import Mathlib
import Definitions.hex_75.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraExtra
import Definitions.hex_7c.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTer
import Definitions.hex_3b.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTail
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistMulTwistTwistSys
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistMul_twist_twistSys_524735d2a69b {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ}
    {x : Fin (N + 1) → Ω} (M : SubSystem S x Ω) (a : ℕ) (m c : ℤ) :
    (twistMul M a m).twist (twistSys S x c) = twistMul M a (m + c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«twistMul_twist_twistSys» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistMul_twist_twistSys_524735d2a69b
