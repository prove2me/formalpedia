-- Prove2me | Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
-- name    : GroundTheory.LocalField.FormalGroup.ltEisenstein_monic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:00.53199+00:00
-- url     : https://prove2.me/theorems/4233d073-7b36-5c9a-b40b-dc6014aefe25
-- title:
--   Formal Group: lt Eisenstein monic
-- statement:
--   The Formal Group construction uses the lt Eisenstein monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L445-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L445-L458

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.ltEisenstein_monic (π : 𝒪[K]) (n : ℕ) : (ltEisenstein π n).Monic ∧
    (ltEisenstein π n).natDegree = (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by sorry
