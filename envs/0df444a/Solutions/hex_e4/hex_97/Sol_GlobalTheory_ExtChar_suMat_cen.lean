-- Prove2me | solution 1 for GlobalTheory.ExtChar.suMat_cen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:36:01.733202+00:00
-- url     : https://prove2.me/submissions/bbc2a737-7eae-470f-a173-5fd62073f64b

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetUnitScalarMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S
open GlobalTheory.DSSU (SUJ)
open GlobalTheory.SqIntSU (scalarMul unitScalar)
noncomputable section
open GlobalTheory GlobalTheory.ExtChar
variable {n : ℕ} (ε : Fin n → Bool)
variable [NeZero n]
namespace GlobalTheory.ExtChar
theorem _root_.solution (j : ZMod n) :
    GlobalTheory.SUChar.suMat ε (cen ε j) = ((ZMod.toCircle j)⁻¹ : Circle) • (1 : Matrix (Fin n) (Fin n) ℂ) := rfl
end GlobalTheory.ExtChar
