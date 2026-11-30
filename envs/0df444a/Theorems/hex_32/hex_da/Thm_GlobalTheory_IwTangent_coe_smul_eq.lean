-- Prove2me | Theorems.hex_32.hex_da.Thm_GlobalTheory_IwTangent_coe_smul_eq
-- name    : GlobalTheory.IwTangent.coe_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:03:32.683632+00:00
-- url     : https://prove2.me/theorems/32da49b1-98ea-5006-9e91-0e037426db82
-- title:
--   Iw Tangent: coe smul eq
-- statement:
--   The Iw Tangent construction uses the coe smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L13-L14

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwTangent
variable {n : ℕ}
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.IwTangent.coe_smul_eq (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : (t : ℂ) • X = t • X := by sorry
