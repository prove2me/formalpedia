-- Prove2me | Theorems.hex_45.hex_18.Thm_GlobalTheory_NormSum_Minor_applyAt0_minorPol_mulR
-- name    : GlobalTheory.NormSum.Minor.applyAt0_minorPol_mulR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:01:00.702133+00:00
-- url     : https://prove2.me/theorems/45187e24-0f45-5eb3-8bdb-84d242d8c1a4
-- title:
--   Minor: apply At0 minor Pol mul R
-- statement:
--   The Minor construction uses the apply At0 minor Pol mul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L157-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L157-L172

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix
variable {D : D7} {a d : ℕ}

theorem GlobalTheory.NormSum.Minor.applyAt0_minorPol_mulR {n : D.what₂.Tau → ℕ} {G : VC D a d → ℂ} (hG : Differentiable ℂ G)
    (u : D.what₂.Tau → Matrix (Fin a) (Fin a) ℂ) (t : Tup D a d n) :
    GL3Theta.applyAt0 D (minorPol D t) (fun z => G (mulR u z)) =
      (∏ τ, (u τ).det ^ n τ) * GL3Theta.applyAt0 D (minorPol D t) G := by sorry
