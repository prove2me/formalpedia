-- Prove2me | Theorems.hex_20.hex_d2.Thm_GlobalTheory_IsSiegel_siegelGaussIntegral_ne_zero
-- name    : GlobalTheory.IsSiegel.siegelGaussIntegral_ne_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:56:28.362795+00:00
-- url     : https://prove2.me/theorems/20d27c14-0b28-4f1c-af2a-1648107aca0f
-- title:
--   Is Siegel: siegel Gauss Integral ne zero
-- statement:
--   The Is Siegel construction uses the siegel Gauss Integral ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsEqTransposeMulDiagonalMul.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsEqTransposeMulDiagonalMul.lean#L194-L196

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SummableLatticeExpNegPiMulNormSqDiv
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.IsSiegel.siegelGaussIntegral_ne_zero {σ : Matrix ι ι ℂ} (h : IsSiegel σ) :
    siegelGaussIntegral σ ≠ 0 := by sorry
