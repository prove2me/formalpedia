-- Prove2me | solution 2 for GlobalTheory.WeightOrderLemmas.wt_y
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:51.621025+00:00
-- url     : https://prove2.me/submissions/c16cbd2a-a107-4d99-a814-5903fb071d9e

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open GlobalTheory.FrameRead
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
theorem solution (t : Ix) (j : Fin q) (b : Fin n) :
    (wt (((t, Sum.inr j), b) : Lt Ix p q n) : ℤ) = 2 * b * (j + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
