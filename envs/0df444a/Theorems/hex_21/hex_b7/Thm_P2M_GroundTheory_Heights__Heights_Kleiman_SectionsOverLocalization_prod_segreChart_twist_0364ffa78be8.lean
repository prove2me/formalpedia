-- Prove2me | Theorems.hex_21.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_twist_0364ffa78be8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_twist_0364ffa78be8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:58.306477+00:00
-- url     : https://prove2.me/theorems/21b72d1a-4484-554d-a218-b1ed63bc8495
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart twist 0364ffa78be8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart twis
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart twist 0364ffa78be8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod segre Chart twist 0364ffa78be8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ZpowMemSubalgebraOfInvMem.lean#L27-L32

import Mathlib
import Definitions.hex_70.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailSide
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Definitions.hex_a7.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubalgebraOfInvMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (pullDeg baseDeg)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_twist_0364ffa78be8 (d c : ∀ k, ι k) (β : K → ℤ) (n : ℤ) :
    ∏ k, segreJoin y ⟨k, segreChart d c k⟩ ^ (-(pullDeg β + n • baseDeg (Sum.inl ()) : Unit ⊕ K → ℤ) k) =
      segreVec y d ^ (-n) * ∏ k, y ⟨k, c k⟩ ^ (-β k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_segreChart_twist» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_segreChart_twist_0364ffa78be8
