-- Prove2me | Theorems.hex_41.hex_50.Thm_GlobalTheory_CentreAvg_avg_mem_ccMat
-- name    : GlobalTheory.CentreAvg.avg_mem_ccMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:07.450317+00:00
-- url     : https://prove2.me/theorems/41502189-99e5-5166-aaac-a5a0373b9b6f
-- title:
--   Centre Avg: avg mem cc Mat
-- statement:
--   The Centre Avg construction uses the avg mem cc Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatCoordScalarMul.lean#L31-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatCoordScalarMul.lean#L31-L64

import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.OpTrace GlobalTheory.HCChar GlobalTheory.SUChar
open GlobalTheory.Orb (ujMat ujRep CcMat IsCharFn IsRegSS)
open GlobalTheory.DSSU (SUJ SUset Ext)
open GlobalTheory.SqIntSU (scalarMul circleHaar)
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CentreAvg
attribute [local instance] GlobalTheory.SqIntSU.circleBorelMS GlobalTheory.SqIntSU.circleBorelSpace GlobalTheory.SqIntSU.circleHaar_finite
variable {n : ℕ}

theorem GlobalTheory.CentreAvg.avg_mem_ccMat : ∀ (n : ℕ) (ε : Fin n → Bool) (m : ℤ) (f : UJ ε → ℂ), f ∈ CcMat (ujMat ε) →
    (fun g : SUJ ε => ∫ z, f (scalarMul ε (z, g)) * (z : ℂ) ^ m ∂circleHaar) ∈ CcMat (suMat ε) := by sorry
