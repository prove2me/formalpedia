-- Prove2me | Theorems.hex_05.hex_cb.Thm_GroundTheory_LocalField_FormalGroup_map_residue_ltPolyIter
-- name    : GroundTheory.LocalField.FormalGroup.map_residue_ltPolyIter
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:35.686353+00:00
-- url     : https://prove2.me/theorems/05cbd470-6645-554c-89dc-e3eaff0b64a2
-- title:
--   Formal Group: map residue lt Poly Iter
-- statement:
--   The Formal Group construction uses the map residue lt Poly Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L423-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L423-L431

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

theorem GroundTheory.LocalField.FormalGroup.map_residue_ltPolyIter (π : 𝒪[K]) (hπ : Irreducible π) (n : ℕ) :
    (ltPolyIter π n).map (IsLocalRing.residue 𝒪[K]) = X ^ Nat.card 𝓀[K] ^ n := by sorry
