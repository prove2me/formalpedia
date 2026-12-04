-- Prove2me | Theorems.hex_3c.hex_79.Thm_GlobalTheory_UnitaryCharRot_lowerUnip_neg
-- name    : GlobalTheory.UnitaryCharRot.lowerUnip_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:23.612282+00:00
-- url     : https://prove2.me/theorems/3c79be30-21f8-5726-9b5a-4e05d44ffad9
-- title:
--   Unitary Char Rot: lower Unip neg
-- statement:
--   The Unitary Char Rot construction uses the lower Unip neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L50-L53

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCharRot
open Complex

theorem GlobalTheory.UnitaryCharRot.lowerUnip_neg (u : ℝ) : lowerUnip u * lowerUnip (-u) = 1 := by sorry
