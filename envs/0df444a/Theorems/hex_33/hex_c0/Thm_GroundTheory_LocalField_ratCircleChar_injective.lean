-- Prove2me | Theorems.hex_33.hex_c0.Thm_GroundTheory_LocalField_ratCircleChar_injective
-- name    : GroundTheory.LocalField.ratCircleChar_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:05:36.682288+00:00
-- url     : https://prove2.me/theorems/33c0e8b4-3227-44b4-830d-f9eebca461bf
-- title:
--   Local Field: rat Circle Char injective
-- statement:
--   The Local Field construction uses the rat Circle Char injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalFourierExistence.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalFourierExistence.lean#L40-L41

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_a9.hex_b5.Def_GroundTheory_LocalFields_LocalFourierExistence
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
open ValuativeRel Topology Filter
open scoped WithZero Pointwise

theorem GroundTheory.LocalField.ratCircleChar_injective : Function.Injective ratCircleChar := by sorry
