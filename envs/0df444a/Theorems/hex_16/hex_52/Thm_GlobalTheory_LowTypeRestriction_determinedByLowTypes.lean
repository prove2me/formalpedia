-- Prove2me | Theorems.hex_16.hex_52.Thm_GlobalTheory_LowTypeRestriction_determinedByLowTypes
-- name    : GlobalTheory.LowTypeRestriction.determinedByLowTypes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:47:59.448892+00:00
-- url     : https://prove2.me/theorems/1652d30d-605f-52c7-8ea6-29fe77d396de
-- title:
--   Low Type Restriction: determined By Low Types
-- statement:
--   The Low Type Restriction construction uses the determined By Low Types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminedByLowTypes.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminedByLowTypes.lean#L10-L10

import Mathlib
import Definitions.hex_ff.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjOfDetermined
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar
import Definitions.hex_b2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypesStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminedByLowTypes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowTypeRestriction

theorem GlobalTheory.LowTypeRestriction.determinedByLowTypes : DeterminedByLowTypes := by sorry
