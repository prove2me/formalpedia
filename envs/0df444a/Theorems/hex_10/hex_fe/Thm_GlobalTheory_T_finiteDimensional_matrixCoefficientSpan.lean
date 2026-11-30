-- Prove2me | Theorems.hex_10.hex_fe.Thm_GlobalTheory_T_finiteDimensional_matrixCoefficientSpan
-- name    : GlobalTheory.T.finiteDimensional_matrixCoefficientSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:36.613203+00:00
-- url     : https://prove2.me/theorems/10fe0099-d6b6-56e1-b421-47e85847190f
-- title:
--   T: finite Dimensional matrix Coefficient Span
-- statement:
--   The T construction uses the finite Dimensional matrix Coefficient Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalMatrixCoefficientSpanStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalMatrixCoefficientSpanStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalMatrixCoefficientSpan
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalMatrixCoefficientSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_matrixCoefficientSpan : ∀ (K W : Type) [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ K W), FiniteDimensional ℂ (GlobalTheory.Published.AutFin.coeffSpan ρ) := by sorry
