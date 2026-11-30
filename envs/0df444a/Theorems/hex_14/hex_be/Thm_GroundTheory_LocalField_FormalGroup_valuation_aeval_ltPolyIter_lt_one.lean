-- Prove2me | Theorems.hex_14.hex_be.Thm_GroundTheory_LocalField_FormalGroup_valuation_aeval_ltPolyIter_lt_one
-- name    : GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPolyIter_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:36.289114+00:00
-- url     : https://prove2.me/theorems/14be106e-aa36-57d0-9302-159208803796
-- title:
--   Formal Group: valuation aeval lt Poly Iter lt one
-- statement:
--   The Formal Group construction uses the valuation aeval lt Poly Iter lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L198-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L198-L205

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

theorem GroundTheory.LocalField.FormalGroup.valuation_aeval_ltPolyIter_lt_one (n : ℕ) {z : L}
    (hz : valuation L z < 1) :
    valuation L (aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K))) < 1 := by sorry
