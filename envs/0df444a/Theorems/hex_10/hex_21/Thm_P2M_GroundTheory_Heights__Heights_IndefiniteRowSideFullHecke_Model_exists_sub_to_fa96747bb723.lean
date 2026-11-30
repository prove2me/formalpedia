-- Prove2me | Theorems.hex_10.hex_21.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_exists_sub_to_fa96747bb723
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_exists_sub_to_fa96747bb723
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T04:52:55.598977+00:00
-- url     : https://prove2.me/theorems/102129d7-fb4e-467d-a602-129e7d1c8e94
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model exists sub to fa96747bb723: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model exists sub to fa96747bb723
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model exists sub to fa96747bb723 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model exists sub to fa96747bb723 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/SpreadIsoModelIff.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/SpreadIsoModelIff.lean#L162-L171

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_d3.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_SpreadIsoModelIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory AlgebraicGeometry
variable (X : Scheme.{0})

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_exists_sub_to_fa96747bb723 (a m' : ℕ) :
    ∃ w : (subOpen X a m').toScheme ⟶ (invOpen X (a * m')).toScheme,
      w ≫ X.homOfLE (invOpen_le X a m') = (subOpen X a m').ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«exists_sub_to» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_exists_sub_to_fa96747bb723
