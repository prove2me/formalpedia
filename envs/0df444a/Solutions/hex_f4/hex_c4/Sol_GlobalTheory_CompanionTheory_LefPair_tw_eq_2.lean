-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LefPair.tw_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:52:13.724714+00:00
-- url     : https://prove2.me/submissions/d58860d3-fa05-482d-85e6-ccb93b852a4a

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_9b.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableGL
import Theorems.hex_8b.hex_05.Thm_GlobalTheory_LocLanglands_Laws_tw_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Polynomial
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.Tf.Loc
open GlobalTheory.BCT Formalism.BasicNotions
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LefPair
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ)
theorem solution (x d : GL (Fin n) ℂ) : PositivityTheory.RgTw.tw x d = twConj (θ n) x d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
