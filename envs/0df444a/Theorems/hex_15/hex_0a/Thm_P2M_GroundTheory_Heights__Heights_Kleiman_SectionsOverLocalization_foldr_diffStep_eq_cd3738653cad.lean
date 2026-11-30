-- Prove2me | Theorems.hex_15.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldr_diffStep_eq_cd3738653cad
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldr_diffStep_eq_cd3738653cad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:27.340272+00:00
-- url     : https://prove2.me/theorems/150ad3f4-0f38-5787-a9a8-7de5d9ce84eb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization foldr diff Step eq cd3738653cad: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization foldr diff Step eq cd3738
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization foldr diff Step eq cd3738653cad construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization foldr diff Step eq cd3738653cad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L52-L69

import Mathlib
import Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
import Definitions.hex_7b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenRestrictSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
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
open MvPolynomial Filter
noncomputable section
universe u w
variable {K : Type*}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldr_diffStep_eq_cd3738653cad {n : ℕ} (bs : Fin n → K → ℤ) (h : (K → ℤ) → ℤ) (l : List (Fin n))
    (hl : l.Nodup) (m : K → ℤ) :
    (l.map bs).foldr NumbersDVR.diffStep h m =
      ∑ T ∈ l.toFinset.powerset, (-1) ^ T.card * h (m - ∑ i ∈ T, bs i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«foldr_diffStep_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_foldr_diffStep_eq_cd3738653cad
