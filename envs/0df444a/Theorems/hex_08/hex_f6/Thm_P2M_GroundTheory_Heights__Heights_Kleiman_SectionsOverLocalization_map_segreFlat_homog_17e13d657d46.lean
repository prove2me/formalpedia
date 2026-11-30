-- Prove2me | Theorems.hex_08.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:52.393304+00:00
-- url     : https://prove2.me/theorems/08f67f6c-35d1-5524-a738-d59ef112bc44
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map segre Flat homog 17e13d657d46: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map segre Flat homog 17
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map segre Flat homog 17e13d657d46 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map segre Flat homog 17e13d657d46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L237-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L237-L253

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46 (m₀ : ℕ) (m : K → ℕ) :
    (weightedHomogeneousSubmodule F (blockWeight (segreIdx ι)) (Sum.elim (fun _ => m₀) m)).map
        (segreFlat ι F).toLinearMap =
      weightedHomogeneousSubmodule F (blockWeight ι) (m + fun _ => m₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«map_segreFlat_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_segreFlat_homog_17e13d657d46
