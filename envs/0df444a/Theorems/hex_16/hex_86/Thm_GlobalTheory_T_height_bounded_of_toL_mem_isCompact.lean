-- Prove2me | Theorems.hex_16.hex_86.Thm_GlobalTheory_T_height_bounded_of_toL_mem_isCompact
-- name    : GlobalTheory.T.height_bounded_of_toL_mem_isCompact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:42:13.82365+00:00
-- url     : https://prove2.me/theorems/1686d7bc-1241-53ff-b013-902f2fb72e07
-- title:
--   T: height bounded of to L mem is Compact
-- statement:
--   The T construction uses the height bounded of to L mem is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompactStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLeOfIsCompactStatement.lean#L10-L13

import Mathlib
import Definitions.hex_de.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompact
import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOfIsCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_bounded_of_toL_mem_isCompact : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (Q : Set (Lie E a)),
    IsCompact Q → Q ⊆ invSet E a →
    ∃ H : ℝ, ∀ y : GL (Fin a) (Cinf E), toL y.val ∈ Q → GlobalTheory.CuspRep.height y ≤ H := by sorry
