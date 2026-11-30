-- Prove2me | Theorems.hex_07.hex_ad.Thm_GlobalTheory_T_modularFunctionRingOver_isDomain
-- name    : GlobalTheory.T.modularFunctionRingOver_isDomain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:49:13.930163+00:00
-- url     : https://prove2.me/theorems/07ad4a58-0202-5dfe-921f-f92eb533cd7a
-- title:
--   T: modular Function Ring Over is Domain
-- statement:
--   The T construction uses the modular Function Ring Over is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionRingOverIsDomainStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularFunctionRingOverIsDomainStatement.lean#L12-L13

import Mathlib
import Definitions.hex_b3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionRingOverIsDomain
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_6e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionRingOverIsDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modularFunctionRingOver_isDomain : ∀ E : Subring ℂ, IsDomain (GlobalTheory.FN.ring E) := by sorry
