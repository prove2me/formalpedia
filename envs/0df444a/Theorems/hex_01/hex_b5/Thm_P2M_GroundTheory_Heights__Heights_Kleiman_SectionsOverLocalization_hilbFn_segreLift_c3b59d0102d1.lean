-- Prove2me | Theorems.hex_01.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:50.71971+00:00
-- url     : https://prove2.me/theorems/01b5e70d-3af3-5992-b743-505712275654
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization hilb Fn segre Lift c3b59d0102d1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization hilb Fn segre Lift c3b59d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization hilb Fn segre Lift c3b59d0102d1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization hilb Fn segre Lift c3b59d0102d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L277-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L277-L288

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (F : Type*) [Field F]
variable {ι}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1 (W : Ideal (MRing ι F)) (M : Unit ⊕ K → ℤ) (hM : ∀ j, 0 ≤ M j) :
    hilbFn (segreLift ι F W) M = hilbFn W (fun k => M (Sum.inr k) + M (Sum.inl ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«hilbFn_segreLift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_hilbFn_segreLift_c3b59d0102d1
