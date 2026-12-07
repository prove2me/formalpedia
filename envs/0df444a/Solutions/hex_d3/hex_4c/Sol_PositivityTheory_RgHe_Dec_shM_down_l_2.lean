-- Prove2me | solution 2 for PositivityTheory.RgHe.Dec.shM_down_l
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:10.963477+00:00
-- url     : https://prove2.me/submissions/8e01453b-83e1-40ad-be03-94bf4bb164ad

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
theorem solution (mu : Fin n → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) (s : Fin (n + 1)) :
    shM mu (Function.update b (Sum.inl s) (b (Sum.inl s) - 1)) = shM mu b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
