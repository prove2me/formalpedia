-- Prove2me | Theorems.hex_00.hex_d5.Thm_GlobalTheory_Cartier_CartierDiv_sections_zero_eq_one
-- name    : GlobalTheory.Cartier.CartierDiv.sections_zero_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:52:20.480659+00:00
-- url     : https://prove2.me/theorems/00d5424d-5faa-5f72-ab9f-da2b3e0169fc
-- title:
--   Cartier Div: sections zero eq one
-- statement:
--   The Cartier Div construction uses the sections zero eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsZeroDivisor.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsZeroDivisor.lean#L7-L18

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_2d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsZeroDivisor
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv

theorem GlobalTheory.Cartier.CartierDiv.sections_zero_eq_one (X : Scheme.{0}) [IsIntegral X] :
    (0 : CartierDiv X).sections = 1 := by sorry
