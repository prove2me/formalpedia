-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish.entry_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:51:56.920058+00:00
-- url     : https://prove2.me/submissions/792affd8-0774-49d7-815c-29ad0ac815a7

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_18.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleEqNormModuleStatement
import Definitions.hex_79.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBoundedOnCompactStatement
import Definitions.hex_33.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionBoundedLargeNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
open GlobalTheory.CompanionTheory.SW.WBox (cK)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
theorem _root_.solution {X : Fin 1 → Fin 1 → E} (h : X ≠ 0) : X 0 0 ≠ 0 := fun h0 => h (by
  funext a i
  rw [Subsingleton.elim a 0, Subsingleton.elim i 0, h0]
  rfl)
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Vanish
