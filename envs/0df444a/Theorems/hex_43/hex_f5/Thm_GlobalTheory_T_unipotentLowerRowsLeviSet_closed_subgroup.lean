-- Prove2me | Theorems.hex_43.hex_f5.Thm_GlobalTheory_T_unipotentLowerRowsLeviSet_closed_subgroup
-- name    : GlobalTheory.T.unipotentLowerRowsLeviSet_closed_subgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:42:11.269311+00:00
-- url     : https://prove2.me/theorems/43f5c811-48fd-5a42-942f-3a304992cefb
-- title:
--   T: unipotent Lower Rows Levi Set closed subgroup
-- statement:
--   The T construction uses the unipotent Lower Rows Levi Set closed subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentLowerRowsLeviSetClosedSubgroupStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentLowerRowsLeviSetClosedSubgroupStatement.lean#L7-L8

import Mathlib
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotentLowerRowsLeviSet_closed_subgroup : ∀ (n r : ℕ), (∀ g ∈ levSet n r, ∀ h ∈ levSet n r, g * h ∈ levSet n r) ∧ (∀ g ∈ levSet n r, g⁻¹ ∈ levSet n r) ∧ (∀ u ∈ GlobalTheory.SmGL.unipB ℂ (Fin n), u ∈ levSet n r) ∧ IsClosed (levSet n r) := by sorry
