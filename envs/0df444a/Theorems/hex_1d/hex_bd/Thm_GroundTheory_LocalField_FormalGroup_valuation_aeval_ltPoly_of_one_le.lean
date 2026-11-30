-- Prove2me | Theorems.hex_1d.hex_bd.Thm_GroundTheory_LocalField_FormalGroup_valuation_aeval_ltPoly_of_one_le
-- name    : GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPoly_of_one_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:57.249838+00:00
-- url     : https://prove2.me/theorems/1dbd3d58-2a57-51ef-a9fa-e3053c4271a7
-- title:
--   Formal Group: valuation aeval lt Poly of one le
-- statement:
--   The Formal Group construction uses the valuation aeval lt Poly of one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L151-L159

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
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPoly_of_one_le (hπ : Irreducible π) {z : L} (hz : 1 ≤ valuation L z) :
    valuation L (aeval z ((ltPoly π).map (algebraMap 𝒪[K] K))) = valuation L z ^ Nat.card 𝓀[K] := by sorry
