-- Prove2me | Theorems.hex_30.hex_a8.Thm_GlobalTheory_CentreAvg_matCoord_scalarMul
-- name    : GlobalTheory.CentreAvg.matCoord_scalarMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:15.767389+00:00
-- url     : https://prove2.me/theorems/30a8d454-2290-572e-b219-def5c325af44
-- title:
--   Centre Avg: mat Coord scalar Mul
-- statement:
--   The Centre Avg construction uses the mat Coord scalar Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatCoordScalarMul.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatCoordScalarMul.lean#L26-L29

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

theorem GlobalTheory.CentreAvg.matCoord_scalarMul (ε : Fin n → Bool) (z : Circle) (g : SUJ ε) :
    GlobalTheory.Orb.matCoord (ujMat ε) (scalarMul ε (z, g)) = (z : ℂ) • GlobalTheory.Orb.matCoord (suMat ε) g := by sorry
