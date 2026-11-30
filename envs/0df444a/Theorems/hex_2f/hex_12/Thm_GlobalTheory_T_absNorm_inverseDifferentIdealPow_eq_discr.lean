-- Prove2me | Theorems.hex_2f.hex_12.Thm_GlobalTheory_T_absNorm_inverseDifferentIdealPow_eq_discr
-- name    : GlobalTheory.T.absNorm_inverseDifferentIdealPow_eq_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:16:22.723253+00:00
-- url     : https://prove2.me/theorems/2f12ced8-0d7c-5896-828c-e24b2ba2190e
-- title:
--   T: abs Norm inverse Different Ideal Pow eq discr
-- statement:
--   The T construction uses the abs Norm inverse Different Ideal Pow eq discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsNormInverseDifferentIdealPowEqDiscrStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AbsNormInverseDifferentIdealPowEqDiscrStatement.lean#L7-L8

import Mathlib
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscr
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsNormInverseDifferentIdealPowEqDiscrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absNorm_inverseDifferentIdealPow_eq_discr : ∀ (K : Type) [Field K] [NumberField K] (j : ℕ), (FractionalIdeal.absNorm (dInv K j) : ℝ) = (|(discr K : ℝ)| ^ j)⁻¹ := by sorry
