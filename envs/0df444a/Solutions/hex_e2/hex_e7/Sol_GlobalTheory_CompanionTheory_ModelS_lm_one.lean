-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.lm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:26:27.819488+00:00
-- url     : https://prove2.me/submissions/6530e1ff-b60d-41f8-800b-d46cac425f3f

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Theorems.hex_87.hex_d0.Thm_GlobalTheory_CompanionTheory_ModelS_ini_injective
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
namespace GlobalTheory.CompanionTheory.ModelS
theorem _root_.solution {n : ℕ} (j : Fin n) : lm j (1 : Mat n) = 1 := by
  unfold lm
  rw [Matrix.submatrix_one _ (ini_injective j), Matrix.det_one]
end GlobalTheory.CompanionTheory.ModelS
