-- Prove2me | Theorems.hex_1d.hex_2c.Thm_GlobalTheory_JointHarm_ColumnDegree_commute_euler
-- name    : GlobalTheory.JointHarm.ColumnDegree.commute_euler
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:12:41.015601+00:00
-- url     : https://prove2.me/theorems/1d2c6245-19e5-578b-aaaa-86aeb452841a
-- title:
--   Column Degree: commute euler
-- statement:
--   The Column Degree construction uses the commute euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L111-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L111-L116

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimirStatement
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.ColumnDegree

theorem GlobalTheory.JointHarm.ColumnDegree.commute_euler {σ : Type} {k n : ℕ} (z : Fin k × Fin n → σ) (hz : Function.Injective z)
    (a b : Fin k) : Commute (∑ i, rowOp ℂ z i i) (rowOp ℂ z a b) := by sorry
