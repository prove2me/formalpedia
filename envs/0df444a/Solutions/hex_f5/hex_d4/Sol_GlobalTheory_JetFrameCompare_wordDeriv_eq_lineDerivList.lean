-- Prove2me | solution 1 for GlobalTheory.JetFrameCompare.wordDeriv_eq_lineDerivList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:17:57.162198+00:00
-- url     : https://prove2.me/submissions/aa8adb5c-ffed-4fb2-b6a0-2f95d62fe364

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TaylorCoefficientForms
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorCoordinateForms
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_78.hex_49.Thm_GlobalTheory_analyticAt_lineDerivList
import Theorems.hex_cf.hex_6a.Thm_GlobalTheory_lineDerivList_cons


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.JetFrameCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.DimensionVariation
variable {E κ W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.JetFrameCompare
theorem _root_.solution (v : κ → E) {F : E → ℂ} (hF : Differentiable ℂ F) (w : List κ) :
    TensorCoordinateForms.wordDeriv v w F = lineDerivList ℂ (w.map v) F := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    funext z
    have h := (analyticAt_lineDerivList
      (SCV.analyticOnNhd_of_differentiable hF Set.univ z (Set.mem_univ z)) (w.map v)).differentiableAt
    rw [List.map_cons, lineDerivList_cons]
    change TensorCoordinateForms.dirDeriv (v x) (TensorCoordinateForms.wordDeriv v w F) z = _
    rw [ih]
    exact h.lineDeriv_eq_fderiv.symm
end GlobalTheory.JetFrameCompare
