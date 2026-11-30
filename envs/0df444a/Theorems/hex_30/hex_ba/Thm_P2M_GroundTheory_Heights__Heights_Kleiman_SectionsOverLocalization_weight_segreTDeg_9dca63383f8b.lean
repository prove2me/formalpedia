-- Prove2me | Theorems.hex_30.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_segreTDeg_9dca63383f8b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_segreTDeg_9dca63383f8b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:04.411442+00:00
-- url     : https://prove2.me/theorems/30ba8969-d91a-5d89-92ef-379f5e16c79f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight segre TDeg 9dca63383f8b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight segre TDeg 9dca6338
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight segre TDeg 9dca63383f8b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight segre TDeg 9dca63383f8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L66-L68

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
variable (R : Type*) [CommRing R]
variable {ι R}
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_segreTDeg_9dca63383f8b (d : (Σ k, segreIdx ι k) →₀ ℕ) :
    Finsupp.weight (segreTDeg ι) d = Finsupp.weight (blockWeight (segreIdx ι)) d (Sum.inl ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«weight_segreTDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_segreTDeg_9dca63383f8b
