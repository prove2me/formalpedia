-- Prove2me | solution 1 for ModelDimension.GSph.rowN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:57:24.183488+00:00
-- url     : https://prove2.me/submissions/2489dbd4-6395-4607-8b84-dde4757cd256

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}
namespace ModelDimension.GSph
theorem _root_.solution (h : HermNorm n) (u : Fin e × Fin n → ℂ) (i : Fin e) : 0 ≤ rowN h u i :=
  Real.sqrt_nonneg _
end ModelDimension.GSph
