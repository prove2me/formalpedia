-- Prove2me | Theorems.hex_16.hex_4f.Thm_GlobalTheory_LineDerSum_hasDerivAt_diag
-- name    : GlobalTheory.LineDerSum.hasDerivAt_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:21.935287+00:00
-- url     : https://prove2.me/theorems/164f26f3-0102-51d6-9ff8-f38460b02194
-- title:
--   Line Der Sum: has Deriv At diag
-- statement:
--   The Line Der Sum construction uses the has Deriv At diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineToGAdDerivative.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineToGAdDerivative.lean#L40-L54

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open scoped TensorProduct Matrix ContDiff
open GlobalTheory GlobalTheory.LineDerSum

theorem GlobalTheory.LineDerSum.hasDerivAt_diag {r : ℕ} (Φ : (Fin r → ℝ) → ℂ) (hΦ : DifferentiableAt ℝ Φ 0) :
    HasDerivAt (fun t : ℝ => Φ fun _ => t) (∑ i, deriv (fun t : ℝ => Φ (Pi.single i t)) 0) 0 := by sorry
