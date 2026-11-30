-- Prove2me | Theorems.hex_22.hex_be.Thm_GlobalTheory_SUVol_DensOne_chart_squeeze
-- name    : GlobalTheory.SUVol.DensOne.chart_squeeze
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:49.487465+00:00
-- url     : https://prove2.me/theorems/22be845f-5b0d-518f-b5f3-0e7f85d0af91
-- title:
--   Dens One: chart squeeze
-- statement:
--   The Dens One construction uses the chart squeeze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L202-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L202-L249

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)

theorem GlobalTheory.SUVol.DensOne.chart_squeeze (hG : G.det ≠ 0) {t : ℝ} (ht : 1 < t) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    chartExp Ψ G hG '' ball 0 (t⁻¹ * ε) ⊆ grpBall (realSU Ψ G) ε ∧
      grpBall (realSU Ψ G) ε ⊆ chartExp Ψ G hG '' ball 0 (t * ε) := by sorry
