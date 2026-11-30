-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.P_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:16:11.880751+00:00
-- url     : https://prove2.me/submissions/b215beb9-d14e-494f-b33e-4f58e3c4983e

import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.KB.StokesSlices
theorem _root_.solution {q : ℕ} (y : Fin (q + 2) → V) (t : Fin (q + 1) → ℝ) (i : Fin (q + 1)) (x : ℝ) :
    y 0 + ∑ j, (Function.update t i x) j • (y j.succ - y 0) =
      (y 0 + ∑ j, t j • (y j.succ - y 0)) + (x - t i) • (y i.succ - y 0) := by
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove (fun j => t j • (y j.succ - y 0)) i]
  have hne : ∀ j : Fin q, Function.update t i x (i.succAbove j) = t (i.succAbove j) := fun j =>
    Function.update_of_ne (Fin.succAbove_ne i j) _ _
  simp only [hne, Function.update_self, sub_smul]
  abel
end PositivityTheory.KB.StokesSlices
