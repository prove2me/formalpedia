-- Prove2me | solution 1 for GlobalTheory.CentralCharSU.continuous_suMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:30:03.781821+00:00
-- url     : https://prove2.me/submissions/292b3d7a-4e35-4a46-81d1-6e56ebc17a06

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_77.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtension
import Definitions.hex_64.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparableCharpolyConstSmul
import Theorems.hex_ad.hex_a5.Thm_GlobalTheory_SUChar_isInducing_suMat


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
noncomputable section
open GlobalTheory GlobalTheory.CentralCharSU
attribute [local instance] GlobalTheory.SqIntSU.locallyCompact_special GlobalTheory.SqIntSU.secondCountable_special
namespace GlobalTheory.CentralCharSU
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : Continuous (suMat ε) :=
  (isInducing_suMat ε).continuous
end GlobalTheory.CentralCharSU
