-- Prove2me | Theorems.hex_0d.hex_e2.Thm_GlobalTheory_JointHarm_ColumnDegree_rowOp_mem
-- name    : GlobalTheory.JointHarm.ColumnDegree.rowOp_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:12:44.421743+00:00
-- url     : https://prove2.me/theorems/0de29237-1cc5-5d8d-9bef-5a2efc0e2ef8
-- title:
--   Column Degree: row Op mem
-- statement:
--   The Column Degree construction uses the row Op mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnDegrees.lean#L46-L51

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

theorem GlobalTheory.JointHarm.ColumnDegree.rowOp_mem {σ I J : Type} [Fintype J] (z : I × J → σ) (a b : I) (N : ℕ)
    (Q : MvPolynomial σ ℂ) (hQ : Q ∈ restrictTotalDegree σ ℂ N) :
    rowOp ℂ z a b Q ∈ restrictTotalDegree σ ℂ N := by sorry
