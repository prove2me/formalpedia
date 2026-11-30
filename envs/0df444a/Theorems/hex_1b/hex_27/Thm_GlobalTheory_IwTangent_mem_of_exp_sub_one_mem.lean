-- Prove2me | Theorems.hex_1b.hex_27.Thm_GlobalTheory_IwTangent_mem_of_exp_sub_one_mem
-- name    : GlobalTheory.IwTangent.mem_of_exp_sub_one_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:21.310785+00:00
-- url     : https://prove2.me/theorems/1b271569-4bbc-50a9-b5b3-126680261d9e
-- title:
--   Iw Tangent: mem of exp sub one mem
-- statement:
--   The Iw Tangent construction uses the mem of exp sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LieAlgebraOfIsCutOutByRealMatrixAlgebra.lean#L32-L40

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

theorem GlobalTheory.IwTangent.mem_of_exp_sub_one_mem (T : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) - 1 ∈ T) : X ∈ T := by sorry
