-- Prove2me | solution 1 for GlobalTheory.CentreAvg.ujMat_scalarMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:17:52.662352+00:00
-- url     : https://prove2.me/submissions/5dd4a451-f211-434f-a682-8f9db08a2737

import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_35.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatCoordScalarMul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_SqIntSU_scalarMul_apply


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
namespace GlobalTheory.CentreAvg
theorem _root_.solution (ε : Fin n → Bool) (z : Circle) (g : SUJ ε) :
    ujMat ε (scalarMul ε (z, g)) = (z : ℂ) • suMat ε g := by
  rw [GlobalTheory.SqIntSU.scalarMul_apply, map_mul,
    show ujMat ε (GlobalTheory.SqIntSU.unitScalar ε z) = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) from rfl,
    Matrix.smul_mul, Matrix.one_mul]
  rfl
end GlobalTheory.CentreAvg
