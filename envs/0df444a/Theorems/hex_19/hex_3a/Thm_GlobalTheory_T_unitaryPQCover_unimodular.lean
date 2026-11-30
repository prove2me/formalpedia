-- Prove2me | Theorems.hex_19.hex_3a.Thm_GlobalTheory_T_unitaryPQCover_unimodular
-- name    : GlobalTheory.T.unitaryPQCover_unimodular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:51:57.878699+00:00
-- url     : https://prove2.me/theorems/193ac5a8-592b-57ca-9127-4751620f3b6b
-- title:
--   T: unitary PQCover unimodular
-- statement:
--   The T construction uses the unitary PQCover unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPQCoverUnimodularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPQCoverUnimodularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_87.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodular
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryPQCover_unimodular : ∀ (p q : ℕ) (T : GrpData p q), T.haar.IsMulRightInvariant ∧ T.haar.IsInvInvariant ∧ LocallyCompactSpace T.G ∧ SecondCountableTopology T.G ∧ T2Space T.G := by sorry
